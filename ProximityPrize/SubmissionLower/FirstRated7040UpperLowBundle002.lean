import ProximityPrize.SubmissionLower.FirstRated7040UpperLowBundle001
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle000
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle001
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle002
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle003
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle004
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle005
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCore

section BundlePiece0

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.UpperLow7040

namespace R7H1

namespace p6
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 344482⟩
  | 3 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 242, 5, 778299, 1374443, 50521561080, 49543280826, 0⟩, ⟨1, 205, 4, 1374444, 1763746, 28975188996, 28649625573, 0⟩, ⟨2, 205, 4, 1763747, 2224594, 0, 0, 0⟩, ⟨3, 172, 1, 2224595, 4434613, 312873419925, 312763114269, 0⟩]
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
  | 0 => (410697, 65156462, 21615118, 12342490678)
  | 1 => (244800, 32555850, 10803500, 5170494750)
  | 2 => (244800, 32555850, 10803500, 5170494750)
  | 3 => (244800, 32555850, 10803500, 5170494750)
  | _ => (410697, 65156462, 21615118, 12342490678)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 6) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_278_81_42.symm
  | 1, _ => groupStats_233_68_33.symm
  | 2, _ => groupStats_233_68_33.symm
  | 3, _ => groupStats_233_68_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 6 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 6 7 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p6

namespace p7
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 344482⟩
  | 3 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 246, 5, 909370, 1516913, 29857561080, 28883382630, 0⟩, ⟨1, 209, 4, 1516914, 1898733, 9391188996, 9068055213, 0⟩, ⟨2, 208, 4, 1898734, 2379715, 0, 0, 0⟩, ⟨3, 174, 1, 2379716, 4434613, 308169418455, 308059112799, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 7 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 7 7 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p7

namespace p8
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 344465⟩
  | _ => ⟨239, 75, 34, 3200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 201, 4, 1040441, 1631345, 59902155809, 59422016150, 0⟩, ⟨1, 213, 4, 1631346, 2006871, 0, 0, 0⟩, ⟨2, 211, 4, 2006872, 2492918, 0, 0, 0⟩, ⟨0, 189, 2, 2492919, 3707868, 81004500864, 80758097219, 0⟩, ⟨0, 246, 3, 3707869, 4434613, 0, 0, 0⟩]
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
  | 0 => (baseRank_68_33, tailRank_68_33)
  | 1 => (baseRank_68_33, tailRank_68_33)
  | 2 => (baseRank_68_33, tailRank_68_33)
  | _ => (baseRank_68_33, tailRank_68_33)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => rank_eq_68_33.symm
  | 1, _ => rank_eq_68_33.symm
  | 2, _ => rank_eq_68_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (242352, 31986690, 10692966, 5038164438)
  | 1 => (242352, 31986690, 10692966, 5038164438)
  | 2 => (242352, 31986690, 10692966, 5038164438)
  | _ => (242352, 31986690, 10692966, 5038164438)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 8) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_231_68_33.symm
  | 1, _ => groupStats_231_68_33.symm
  | 2, _ => groupStats_231_68_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 8 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 8 7 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p8

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 344462⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 206, 4, 1171512, 1704155, 47806809300, 47328170220, 0⟩, ⟨0, 215, 4, 1704156, 2047114, 0, 0, 0⟩, ⟨1, 212, 4, 2047115, 2514941, 0, 0, 0⟩, ⟨2, 206, 3, 2514942, 3116158, 0, 0, 0⟩, ⟨2, 212, 2, 3116159, 4434613, 0, 0, 0⟩]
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
  | 0 => (baseRank_68_33, tailRank_68_33)
  | 1 => (baseRank_68_33, tailRank_68_33)
  | 2 => (baseRank_68_33, tailRank_68_33)
  | _ => (baseRank_68_33, tailRank_68_33)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => rank_eq_68_33.symm
  | 1, _ => rank_eq_68_33.symm
  | 2, _ => rank_eq_68_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (241128, 31703946, 10637699, 4972850574)
  | 1 => (241128, 31703946, 10637699, 4972850574)
  | 2 => (241128, 31703946, 10637699, 4972850574)
  | _ => (241128, 31703946, 10637699, 4972850574)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_230_68_33.symm
  | 1, _ => groupStats_230_68_33.symm
  | 2, _ => groupStats_230_68_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 9 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 9 7 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 344520⟩
  | 2 => ⟨239, 75, 34, 3200000, 344450⟩
  | 3 => ⟨239, 75, 34, 3200000, 344523⟩
  | 4 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 211, 4, 1302583, 1866525, 28222809300, 27746599860, 0⟩, ⟨1, 206, 4, 1866526, 2253399, 0, 0, 0⟩, ⟨2, 217, 4, 2253400, 2733644, 0, 0, 0⟩, ⟨3, 210, 3, 2733645, 3425048, 8725842135, 8503287111, 0⟩, ⟨4, 213, 2, 3425049, 4434613, 0, 0, 0⟩]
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
  | 0 => (baseRank_68_33, tailRank_68_33)
  | 1 => (baseRank_68_33, tailRank_68_33)
  | 2 => (baseRank_68_33, tailRank_68_33)
  | 3 => (baseRank_68_33, tailRank_68_33)
  | 4 => (baseRank_68_33, tailRank_68_33)
  | _ => (baseRank_68_33, tailRank_68_33)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => rank_eq_68_33.symm
  | 1, _ => rank_eq_68_33.symm
  | 2, _ => rank_eq_68_33.symm
  | 3, _ => rank_eq_68_33.symm
  | 4, _ => rank_eq_68_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (239904, 31422426, 10582432, 4908100974)
  | 1 => (239904, 31422426, 10582432, 4908100974)
  | 2 => (239904, 31422426, 10582432, 4908100974)
  | 3 => (239904, 31422426, 10582432, 4908100974)
  | 4 => (239904, 31422426, 10582432, 4908100974)
  | _ => (239904, 31422426, 10582432, 4908100974)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_229_68_33.symm
  | 1, _ => groupStats_229_68_33.symm
  | 2, _ => groupStats_229_68_33.symm
  | 3, _ => groupStats_229_68_33.symm
  | 4, _ => groupStats_229_68_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 1481 2030 4434613 (323, 109, 54, 4200000) 10 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 7 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 229764⟩
  | 2 => ⟨239, 75, 34, 3200000, 68300⟩
  | 3 => ⟨239, 75, 34, 3200000, 344512⟩
  | 4 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 215, 4, 1433654, 1999009, 8638809300, 8165029500, 0⟩, ⟨1, 210, 4, 1999010, 2415588, 0, 0, 0⟩, ⟨2, 219, 4, 2415589, 2889718, 0, 0, 0⟩, ⟨3, 213, 3, 2889719, 3590206, 0, 0, 0⟩, ⟨4, 215, 2, 3590207, 4434613, 0, 0, 0⟩]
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
  | 0 => (baseRank_68_33, tailRank_68_33)
  | 1 => (baseRank_68_33, tailRank_68_33)
  | 2 => (baseRank_68_33, tailRank_68_33)
  | 3 => (baseRank_68_33, tailRank_68_33)
  | 4 => (baseRank_68_33, tailRank_68_33)
  | _ => (baseRank_68_33, tailRank_68_33)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => rank_eq_68_33.symm
  | 1, _ => rank_eq_68_33.symm
  | 2, _ => rank_eq_68_33.symm
  | 3, _ => rank_eq_68_33.symm
  | 4, _ => rank_eq_68_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (238680, 31142130, 10527165, 4843913190)
  | 1 => (238680, 31142130, 10527165, 4843913190)
  | 2 => (238680, 31142130, 10527165, 4843913190)
  | 3 => (238680, 31142130, 10527165, 4843913190)
  | 4 => (238680, 31142130, 10527165, 4843913190)
  | _ => (238680, 31142130, 10527165, 4843913190)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_228_68_33.symm
  | 1, _ => groupStats_228_68_33.symm
  | 2, _ => groupStats_228_68_33.symm
  | 3, _ => groupStats_228_68_33.symm
  | 4, _ => groupStats_228_68_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 1481 2030 4434613 (323, 109, 54, 4200000) 11 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 7 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 344526⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 276, 5, 1564725, 2075398, 1821144510, 687288690, 0⟩, ⟨1, 200, 3, 2075399, 2500205, 40327678108, 39968143920, 0⟩, ⟨2, 213, 3, 2500206, 2978175, 54581802610, 54337867151, 0⟩, ⟨3, 214, 3, 2978176, 3625953, 0, 0, 0⟩, ⟨1, 216, 2, 3625954, 4434613, 0, 0, 0⟩]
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
  | 0 => (476010, 78467475, 26582256, 15411976365)
  | 1 => (237456, 30863058, 10471898, 4780284774)
  | 2 => (237456, 30863058, 10471898, 4780284774)
  | 3 => (237456, 30863058, 10471898, 4780284774)
  | _ => (476010, 78467475, 26582256, 15411976365)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_288_86_42.symm
  | 1, _ => groupStats_227_68_33.symm
  | 2, _ => groupStats_227_68_33.symm
  | 3, _ => groupStats_227_68_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 12 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 7 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 344532⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 280, 5, 1695796, 2163370, 60361482240, 59036842512, 0⟩, ⟨1, 202, 3, 2163371, 2580949, 42479992539, 42120191329, 0⟩, ⟨2, 215, 3, 2580950, 3051494, 37218606975, 36978558543, 0⟩, ⟨3, 215, 3, 3051495, 3667465, 0, 0, 0⟩, ⟨1, 218, 2, 3667466, 4434613, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 13 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 7 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 344521⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 292, 5, 1826867, 2303286, 169689748790, 168541778429, 0⟩, ⟨1, 206, 3, 2303287, 2720364, 60798114981, 60436041179, 0⟩, ⟨2, 222, 3, 2720365, 3207894, 28485789579, 28239918348, 0⟩, ⟨3, 218, 3, 3207895, 3857963, 0, 0, 0⟩, ⟨1, 219, 2, 3857964, 4434613, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 14 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 7 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 344499⟩
  | 3 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨323, 109, 54, 4200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 292, 5, 1957938, 2449604, 60075695504, 58422347428, 0⟩, ⟨1, 211, 3, 2449605, 2839915, 51202611349, 50962564505, 0⟩, ⟨1, 225, 3, 2839916, 3341778, 33788176665, 33536520747, 0⟩, ⟨2, 221, 3, 3341779, 4023788, 0, 0, 0⟩, ⟨3, 220, 2, 4023789, 4434613, 0, 0, 0⟩]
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
  | 0 => (697632, 124615868, 46106788, 26286067340)
  | 1 => (233784, 30033186, 10306097, 4592731254)
  | 2 => (233784, 30033186, 10306097, 4592731254)
  | 3 => (233784, 30033186, 10306097, 4592731254)
  | _ => (697632, 124615868, 46106788, 26286067340)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_308_102_53.symm
  | 1, _ => groupStats_224_68_33.symm
  | 2, _ => groupStats_224_68_33.symm
  | 3, _ => groupStats_224_68_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 15 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 7 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 344479⟩
  | 3 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨323, 109, 54, 4200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 307, 5, 2089009, 2616480, 80921449700, 79266131204, 0⟩, ⟨1, 216, 3, 2616481, 3046333, 38850602610, 38608618803, 0⟩, ⟨1, 224, 3, 3046334, 3539165, 0, 0, 0⟩, ⟨2, 225, 3, 3539166, 4272215, 0, 0, 0⟩, ⟨3, 222, 2, 4272216, 4434613, 0, 0, 0⟩]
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
  | 0 => (694928, 123783036, 45923358, 26029555084)
  | 1 => (232560, 29759010, 10250830, 4531315830)
  | 2 => (232560, 29759010, 10250830, 4531315830)
  | 3 => (232560, 29759010, 10250830, 4531315830)
  | _ => (694928, 123783036, 45923358, 26029555084)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_307_102_53.symm
  | 1, _ => groupStats_223_68_33.symm
  | 2, _ => groupStats_223_68_33.symm
  | 3, _ => groupStats_223_68_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 16 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 16 7 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 344540⟩
  | 3 => ⟨239, 75, 34, 3200000, 344471⟩
  | _ => ⟨323, 109, 54, 4200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 310, 5, 2220080, 2748214, 12780649700, 11131772132, 0⟩, ⟨1, 222, 3, 2748215, 3185736, 28248989579, 28003147726, 0⟩, ⟨2, 217, 3, 3185737, 3703638, 0, 0, 0⟩, ⟨3, 228, 3, 3703639, 4434613, 0, 0, 0⟩]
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
  | 0 => (692224, 122952908, 45739928, 25774705788)
  | 1 => (231336, 29486058, 10195563, 4470447534)
  | 2 => (231336, 29486058, 10195563, 4470447534)
  | 3 => (231336, 29486058, 10195563, 4470447534)
  | _ => (692224, 122952908, 45739928, 25774705788)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_306_102_53.symm
  | 1, _ => groupStats_222_68_33.symm
  | 2, _ => groupStats_222_68_33.symm
  | 3, _ => groupStats_222_68_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 17 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 7 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 344554⟩
  | 3 => ⟨239, 75, 34, 3200000, 344473⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 268, 4, 2351151, 2777008, 0, 0, 0⟩, ⟨1, 223, 3, 2777009, 3215294, 29784985260, 29537238204, 0⟩, ⟨2, 217, 3, 3215295, 3707524, 0, 0, 0⟩, ⟨3, 228, 3, 3707525, 4434613, 0, 0, 0⟩]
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
  | 0 => (390033, 59525522, 20502706, 10807813282)
  | 1 => (230112, 29214330, 10140296, 4410123918)
  | 2 => (230112, 29214330, 10140296, 4410123918)
  | 3 => (230112, 29214330, 10140296, 4410123918)
  | _ => (390033, 59525522, 20502706, 10807813282)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_266_81_42.symm
  | 1, _ => groupStats_221_68_33.symm
  | 2, _ => groupStats_221_68_33.symm
  | 3, _ => groupStats_221_68_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 18 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 18 7 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 344510⟩
  | 3 => ⟨239, 75, 34, 3200000, 344759⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 281, 4, 2482222, 2950462, 89383315608, 88465322583, 0⟩, ⟨1, 222, 3, 2950463, 3423510, 7461802610, 7223712976, 0⟩, ⟨2, 222, 3, 3423511, 4013907, 0, 0, 0⟩, ⟨3, 201, 2, 4013908, 4434613, 55487650140, 55341871740, 0⟩]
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
  | 0 => (462465, 74607150, 25808084, 14311729560)
  | 1 => (228888, 28943826, 10085029, 4350342534)
  | 2 => (228888, 28943826, 10085029, 4350342534)
  | 3 => (228888, 28943826, 10085029, 4350342534)
  | _ => (462465, 74607150, 25808084, 14311729560)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_281_86_42.symm
  | 1, _ => groupStats_220_68_33.symm
  | 2, _ => groupStats_220_68_33.symm
  | 3, _ => groupStats_220_68_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 19 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 19 7 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 344492⟩
  | 3 => ⟨239, 75, 34, 3200000, 344756⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 285, 4, 2613293, 3119491, 58423315608, 57509163558, 0⟩, ⟨1, 226, 3, 3119492, 3565544, 0, 0, 0⟩, ⟨2, 225, 3, 3565545, 4183294, 0, 0, 0⟩, ⟨3, 203, 2, 4183295, 4434613, 43737250140, 43592929524, 0⟩]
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
  | 0 => (460530, 74063415, 25697488, 14158940025)
  | 1 => (227664, 28674546, 10029762, 4291100934)
  | 2 => (227664, 28674546, 10029762, 4291100934)
  | 3 => (227664, 28674546, 10029762, 4291100934)
  | _ => (460530, 74063415, 25697488, 14158940025)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_280_86_42.symm
  | 1, _ => groupStats_219_68_33.symm
  | 2, _ => groupStats_219_68_33.symm
  | 3, _ => groupStats_219_68_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 20 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 7 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 344503⟩
  | 2 => ⟨239, 75, 34, 3200000, 344727⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 221, 3, 2744364, 3254497, 25919393911, 25675560878, 0⟩, ⟨0, 229, 3, 3254498, 3648117, 0, 0, 0⟩, ⟨1, 226, 3, 3648118, 4273417, 0, 0, 0⟩, ⟨2, 205, 2, 4273418, 4434613, 48422044260, 48274808076, 0⟩]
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
  | 0 => (baseRank_68_33, tailRank_68_33)
  | 1 => (baseRank_68_33, tailRank_68_33)
  | 2 => (baseRank_68_33, tailRank_68_33)
  | _ => (baseRank_68_33, tailRank_68_33)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => rank_eq_68_33.symm
  | 1, _ => rank_eq_68_33.symm
  | 2, _ => rank_eq_68_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (226440, 28406490, 9974495, 4232396670)
  | 1 => (226440, 28406490, 9974495, 4232396670)
  | 2 => (226440, 28406490, 9974495, 4232396670)
  | _ => (226440, 28406490, 9974495, 4232396670)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_218_68_33.symm
  | 1, _ => groupStats_218_68_33.symm
  | 2, _ => groupStats_218_68_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 21 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 7 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 229802⟩
  | 2 => ⟨239, 75, 34, 3200000, 229707⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 225, 3, 2875435, 3438893, 11797789579, 11553988703, 0⟩, ⟨1, 221, 3, 3438894, 3923882, 0, 0, 0⟩, ⟨2, 234, 3, 3923883, 4434613, 0, 0, 0⟩]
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
  | 0 => (baseRank_68_33, tailRank_68_33)
  | 1 => (baseRank_68_33, tailRank_68_33)
  | 2 => (baseRank_68_33, tailRank_68_33)
  | _ => (baseRank_68_33, tailRank_68_33)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => rank_eq_68_33.symm
  | 1, _ => rank_eq_68_33.symm
  | 2, _ => rank_eq_68_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (225216, 28139658, 9919228, 4174227294)
  | 1 => (225216, 28139658, 9919228, 4174227294)
  | 2 => (225216, 28139658, 9919228, 4174227294)
  | _ => (225216, 28139658, 9919228, 4174227294)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_217_68_33.symm
  | 1, _ => groupStats_217_68_33.symm
  | 2, _ => groupStats_217_68_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 22 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 7 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 153301⟩
  | 2 => ⟨239, 75, 34, 3200000, 344768⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 229, 3, 3006506, 3594996, 9416706975, 9061007679, 0⟩, ⟨1, 224, 3, 3594997, 4131159, 0, 0, 0⟩, ⟨2, 202, 2, 4131160, 4434613, 41394853080, 41251990248, 0⟩]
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
  | 0 => (baseRank_68_33, tailRank_68_33)
  | 1 => (baseRank_68_33, tailRank_68_33)
  | 2 => (baseRank_68_33, tailRank_68_33)
  | _ => (baseRank_68_33, tailRank_68_33)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => rank_eq_68_33.symm
  | 1, _ => rank_eq_68_33.symm
  | 2, _ => rank_eq_68_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (223992, 27874050, 9863961, 4116590358)
  | 1 => (223992, 27874050, 9863961, 4116590358)
  | 2 => (223992, 27874050, 9863961, 4116590358)
  | _ => (223992, 27874050, 9863961, 4116590358)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_216_68_33.symm
  | 1, _ => groupStats_216_68_33.symm
  | 2, _ => groupStats_216_68_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 23 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 7 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 344768⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 304, 4, 3137577, 3676484, 21292132899, 19971984692, 0⟩, ⟨1, 206, 2, 3676485, 4219892, 100073223681, 99911409657, 0⟩, ⟨2, 203, 2, 4219893, 4434613, 43737250140, 43592929524, 0⟩]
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
  | 0 => (673296, 117217724, 44455918, 24036869324)
  | 1 => (222768, 27609666, 9808694, 4059483414)
  | 2 => (222768, 27609666, 9808694, 4059483414)
  | _ => (673296, 117217724, 44455918, 24036869324)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_299_102_53.symm
  | 1, _ => groupStats_215_68_33.symm
  | 2, _ => groupStats_215_68_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 24 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 7 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨323, 109, 54, 4200000, 9349⟩
  | 2 => ⟨239, 75, 34, 3200000, 344787⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 303, 4, 3268648, 3622321, 0, 0, 0⟩, ⟨1, 270, 3, 3622322, 4098165, 250402572420, 249812154020, 0⟩, ⟨2, 201, 2, 4098166, 4434613, 55487650140, 55341871740, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_109_54, tailRank_109_54)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_109_54.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_323_109_54.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_102_53, tailRank_102_53)
  | 1 => (baseRank_102_53, tailRank_102_53)
  | 2 => (baseRank_68_33, tailRank_68_33)
  | _ => (baseRank_102_53, tailRank_102_53)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => rank_eq_102_53.symm
  | 1, _ => rank_eq_102_53.symm
  | 2, _ => rank_eq_68_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (670592, 116409228, 44272488, 23795129020)
  | 1 => (670592, 116409228, 44272488, 23795129020)
  | 2 => (221544, 27346506, 9753427, 4002904014)
  | _ => (670592, 116409228, 44272488, 23795129020)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_298_102_53.symm
  | 1, _ => groupStats_298_102_53.symm
  | 2, _ => groupStats_214_68_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 25 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 7 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p25

namespace p26
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 68055⟩
  | 1 => ⟨323, 109, 54, 4200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 68055⟩
private def bonds : List AQInterval := [⟨0, 302, 4, 3399719, 3559887, 23849657150, 22996691137, 0⟩, ⟨1, 312, 4, 3559888, 3971619, 0, 0, 0⟩, ⟨2, 214, 2, 3971620, 4434613, 86018811949, 85854083945, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_109_54, tailRank_109_54)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_109_54.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_323_109_54.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_102_53, tailRank_102_53)
  | 1 => (baseRank_102_53, tailRank_102_53)
  | 2 => (baseRank_68_33, tailRank_68_33)
  | _ => (baseRank_102_53, tailRank_102_53)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => rank_eq_102_53.symm
  | 1, _ => rank_eq_102_53.symm
  | 2, _ => rank_eq_68_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (667888, 115603436, 44089058, 23555003004)
  | 1 => (667888, 115603436, 44089058, 23555003004)
  | 2 => (220320, 27084570, 9698160, 3946849710)
  | _ => (667888, 115603436, 44089058, 23555003004)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 26) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_297_102_53.symm
  | 1, _ => groupStats_297_102_53.symm
  | 2, _ => groupStats_213_68_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 26 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 26 7 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p26

namespace p27
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1572⟩
  | 1 => ⟨323, 109, 54, 4200000, 20495⟩
  | 2 => ⟨239, 75, 34, 3200000, 344747⟩
  | _ => ⟨323, 109, 54, 4200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 311, 4, 3530790, 3821989, 0, 0, 0⟩, ⟨1, 274, 3, 3821990, 4334245, 211594563180, 211004144780, 0⟩, ⟨2, 205, 2, 4334246, 4434613, 31986850140, 31843987308, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_109_54, tailRank_109_54)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_109_54.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_323_109_54.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_102_53, tailRank_102_53)
  | 1 => (baseRank_102_53, tailRank_102_53)
  | 2 => (baseRank_68_33, tailRank_68_33)
  | _ => (baseRank_102_53, tailRank_102_53)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => rank_eq_102_53.symm
  | 1, _ => rank_eq_102_53.symm
  | 2, _ => rank_eq_68_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (665184, 114800348, 43905628, 23316485868)
  | 1 => (665184, 114800348, 43905628, 23316485868)
  | 2 => (219096, 26823858, 9642893, 3891318054)
  | _ => (665184, 114800348, 43905628, 23316485868)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 27) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_296_102_53.symm
  | 1, _ => groupStats_296_102_53.symm
  | 2, _ => groupStats_212_68_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 27 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 27 7 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p27

namespace p28
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 152481⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 152481⟩
private def bonds : List AQInterval := [⟨0, 316, 4, 3661861, 4116148, 0, 0, 0⟩, ⟨1, 214, 2, 4116149, 4434613, 85967611949, 85802890297, 0⟩]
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
  | 0 => (662480, 113999964, 43722198, 23079572204)
  | 1 => (217872, 26564370, 9587626, 3836306598)
  | _ => (662480, 113999964, 43722198, 23079572204)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 28) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_295_102_53.symm
  | 1, _ => groupStats_211_68_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 28 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 28 7 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p28

namespace p29
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 344767⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 275, 3, 3792932, 4307928, 23932986656, 23525938189, 0⟩, ⟨1, 204, 2, 4307929, 4434613, 29644453080, 29503048032, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_88_43, tailRank_88_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_88_43, tailRank_88_43)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_88_43.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_284_88_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_81_42, tailRank_81_42)
  | 1 => (baseRank_68_33, tailRank_68_33)
  | _ => (baseRank_81_42, tailRank_81_42)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => rank_eq_81_42.symm
  | 1, _ => rank_eq_68_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (371091, 54581660, 19482995, 9517275880)
  | 1 => (216648, 26306106, 9532359, 3781812894)
  | _ => (371091, 54581660, 19482995, 9517275880)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 29) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_255_81_42.symm
  | 1, _ => groupStats_210_68_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 29 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 29 7 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p29

namespace p30
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | 1 => ⟨323, 109, 54, 4200000, 101880⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 286, 3, 3924003, 4076765, 164933063497, 164382009632, 0⟩, ⟨1, 293, 3, 4076766, 4434613, 271297415704, 270642805977, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_100_47, tailRank_100_47)
  | 1 => (baseRank_109_54, tailRank_109_54)
  | _ => (baseRank_100_47, tailRank_100_47)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_100_47.symm
  | 1, _ => rank_eq_109_54.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_305_100_47.symm
  | 1, _ => groupStats_323_109_54.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_93_46, tailRank_93_46)
  | 1 => (baseRank_102_53, tailRank_102_53)
  | _ => (baseRank_93_46, tailRank_93_46)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => rank_eq_93_46.symm
  | 1, _ => rank_eq_102_53.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (517752, 82804600, 31166264, 15612459248)
  | 1 => (657072, 112407308, 43355338, 22610533660)
  | _ => (517752, 82804600, 31166264, 15612459248)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 30) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_275_93_46.symm
  | 1, _ => groupStats_293_102_53.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 30 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 30 7 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p30

namespace p31
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 293, 3, 4055074, 4434613, 150638633195, 150077322835, 0⟩]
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
  | 0 => (baseRank_93_46, tailRank_93_46)
  | _ => (baseRank_93_46, tailRank_93_46)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => rank_eq_93_46.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (515496, 82184200, 31026768, 15441849248)
  | _ => (515496, 82184200, 31026768, 15441849248)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 31) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_274_93_46.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 1481 2030 4434613 (323, 109, 54, 4200000) 31 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 31 7 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 297, 3, 4186145, 4434613, 231691406555, 231036908385, 0⟩]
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
  | 0 => (baseRank_102_53, tailRank_102_53)
  | _ => (baseRank_102_53, tailRank_102_53)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => rank_eq_102_53.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (651664, 110825468, 42988478, 22147844108)
  | _ => (651664, 110825468, 42988478, 22147844108)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 32) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_291_102_53.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 1481 2030 4434613 (323, 109, 54, 4200000) 32 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 32 7 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p32

namespace p33
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 301, 3, 4317216, 4434613, 192606197420, 191951767137, 0⟩]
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
  | 0 => (baseRank_102_53, tailRank_102_53)
  | _ => (baseRank_102_53, tailRank_102_53)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => rank_eq_102_53.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (648960, 110038604, 42805048, 21918866684)
  | _ => (648960, 110038604, 42805048, 21918866684)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 33) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_290_102_53.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 1481 2030 4434613 (323, 109, 54, 4200000) 33 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 33 7 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p33

theorem choose (d : Nat) (hd : 7 - 1 ≤ d) (hdHi : d ≤ 33)
    (hLive : lamStartExact d 7 1481 2030 ≤ 4434613) : HasBook d 7 1 := by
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
  | 26 => exact p26.offer
  | 27 => exact p27.offer
  | 28 => exact p28.offer
  | 29 => exact p29.offer
  | 30 => exact p30.offer
  | 31 => exact p31.offer
  | 32 => exact p32.offer
  | 33 => exact p33.offer
  | _ + 34 => omega

end R7H1

end Koala7000.Anchor25QCert.UpperLow7040

end BundlePiece0

section BundlePiece1

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.UpperLow7040

namespace R7H2

namespace p5
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 228689⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 344525⟩
  | _ => ⟨300, 93, 43, 3200000, 228689⟩
private def bonds : List AQInterval := [⟨0, 245, 6, 647228, 1199404, 0, 0, 0⟩, ⟨1, 202, 4, 1199405, 1578300, 43103183229, 42773577552, 0⟩, ⟨2, 211, 4, 1578301, 1961988, 5227977480, 4900788342, 0⟩, ⟨3, 197, 3, 1961989, 2755646, 85519433319, 85283851137, 0⟩, ⟨1, 206, 2, 2755647, 4434613, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 5 7 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 5 7 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p5

namespace p6
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 344482⟩
  | 3 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 242, 5, 778299, 1374443, 50521561080, 49543280826, 0⟩, ⟨1, 205, 4, 1374444, 1763859, 22543188996, 22218423543, 0⟩, ⟨2, 205, 4, 1763860, 2224740, 0, 0, 0⟩, ⟨3, 172, 1, 2224741, 4434613, 310694219925, 310584184626, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 6 7 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 6 7 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p6

namespace p7
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 344480⟩
  | 3 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 246, 5, 909370, 1516913, 29857561080, 28883382630, 0⟩, ⟨1, 210, 4, 1516914, 1896185, 4031183229, 3706424922, 0⟩, ⟨2, 208, 4, 1896186, 2377344, 0, 0, 0⟩, ⟨3, 189, 2, 2377345, 4124799, 36267796451, 36026942953, 0⟩, ⟨3, 244, 3, 4124800, 4434613, 0, 0, 0⟩]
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
  | 0 => (408975, 64677746, 21522417, 12209407630)
  | 1 => (242979, 32191258, 10708236, 5091514648)
  | 2 => (242979, 32191258, 10708236, 5091514648)
  | 3 => (242979, 32191258, 10708236, 5091514648)
  | _ => (408975, 64677746, 21522417, 12209407630)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 7) (b.w - 7) (b.u - 2)
  | 0, _ => groupStats_277_81_41.symm
  | 1, _ => groupStats_232_68_32.symm
  | 2, _ => groupStats_232_68_32.symm
  | 3, _ => groupStats_232_68_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 7 7 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 7 7 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p7

namespace p8
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 344482⟩
  | 3 => ⟨239, 75, 34, 3200000, 344511⟩
  | _ => ⟨239, 75, 34, 3200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 206, 4, 1040441, 1631345, 57886809300, 57406919670, 0⟩, ⟨1, 213, 4, 1631346, 1987871, 0, 0, 0⟩, ⟨2, 210, 4, 1987872, 2471292, 0, 0, 0⟩, ⟨3, 206, 3, 2471293, 3246691, 38633033319, 38403267981, 0⟩, ⟨0, 210, 2, 3246692, 4434613, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 8 7 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 8 7 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p8

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 344546⟩
  | 2 => ⟨239, 75, 34, 3200000, 344472⟩
  | 3 => ⟨239, 75, 34, 3200000, 344545⟩
  | 4 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 207, 4, 1171512, 1726771, 38350809300, 37873343355, 0⟩, ⟨1, 202, 4, 1726772, 2062522, 0, 0, 0⟩, ⟨2, 212, 4, 2062523, 2540781, 0, 0, 0⟩, ⟨3, 206, 3, 2540782, 3182661, 18441046545, 18219036999, 0⟩, ⟨4, 212, 2, 3182662, 4434613, 0, 0, 0⟩]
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
  | 0 => (baseRank_68_32, tailRank_68_32)
  | 1 => (baseRank_68_32, tailRank_68_32)
  | 2 => (baseRank_68_32, tailRank_68_32)
  | 3 => (baseRank_68_32, tailRank_68_32)
  | 4 => (baseRank_68_32, tailRank_68_32)
  | _ => (baseRank_68_32, tailRank_68_32)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 2)
  | 0, _ => rank_eq_68_32.symm
  | 1, _ => rank_eq_68_32.symm
  | 2, _ => rank_eq_68_32.symm
  | 3, _ => rank_eq_68_32.symm
  | 4, _ => rank_eq_68_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (240537, 31625935, 10598104, 4960641763)
  | 1 => (240537, 31625935, 10598104, 4960641763)
  | 2 => (240537, 31625935, 10598104, 4960641763)
  | 3 => (240537, 31625935, 10598104, 4960641763)
  | 4 => (240537, 31625935, 10598104, 4960641763)
  | _ => (240537, 31625935, 10598104, 4960641763)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 7) (b.u - 2)
  | 0, _ => groupStats_230_68_32.symm
  | 1, _ => groupStats_230_68_32.symm
  | 2, _ => groupStats_230_68_32.symm
  | 3, _ => groupStats_230_68_32.symm
  | 4, _ => groupStats_230_68_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 1481 2030 4434613 (323, 109, 54, 4200000) 9 7 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 9 7 2 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 344497⟩
  | 2 => ⟨239, 75, 34, 3200000, 229764⟩
  | 3 => ⟨239, 75, 34, 3200000, 344523⟩
  | 4 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 211, 4, 1302583, 1876237, 18814809300, 18339767040, 0⟩, ⟨1, 207, 4, 1876238, 2269580, 0, 0, 0⟩, ⟨2, 216, 4, 2269581, 2733961, 0, 0, 0⟩, ⟨3, 210, 3, 2733962, 3425420, 4329042135, 4107032589, 0⟩, ⟨4, 213, 2, 3425421, 4434613, 0, 0, 0⟩]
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
  | 0 => (baseRank_68_32, tailRank_68_32)
  | 1 => (baseRank_68_32, tailRank_68_32)
  | 2 => (baseRank_68_32, tailRank_68_32)
  | 3 => (baseRank_68_32, tailRank_68_32)
  | 4 => (baseRank_68_32, tailRank_68_32)
  | _ => (baseRank_68_32, tailRank_68_32)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 2)
  | 0, _ => rank_eq_68_32.symm
  | 1, _ => rank_eq_68_32.symm
  | 2, _ => rank_eq_68_32.symm
  | 3, _ => rank_eq_68_32.symm
  | 4, _ => rank_eq_68_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (239316, 31345105, 10543038, 4896050863)
  | 1 => (239316, 31345105, 10543038, 4896050863)
  | 2 => (239316, 31345105, 10543038, 4896050863)
  | 3 => (239316, 31345105, 10543038, 4896050863)
  | 4 => (239316, 31345105, 10543038, 4896050863)
  | _ => (239316, 31345105, 10543038, 4896050863)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 7) (b.u - 2)
  | 0, _ => groupStats_229_68_32.symm
  | 1, _ => groupStats_229_68_32.symm
  | 2, _ => groupStats_229_68_32.symm
  | 3, _ => groupStats_229_68_32.symm
  | 4, _ => groupStats_229_68_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 1481 2030 4434613 (323, 109, 54, 4200000) 10 7 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 7 2 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 102291⟩
  | 2 => ⟨239, 75, 34, 3200000, 68346⟩
  | 3 => ⟨239, 75, 34, 3200000, 344513⟩
  | 4 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 215, 4, 1433654, 1998561, 0, 0, 0⟩, ⟨1, 210, 4, 1998562, 2414971, 0, 0, 0⟩, ⟨2, 211, 4, 2414972, 2891805, 0, 0, 0⟩, ⟨3, 213, 3, 2891806, 3592555, 0, 0, 0⟩, ⟨4, 215, 2, 3592556, 4434613, 0, 0, 0⟩]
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
  | 0 => (baseRank_68_32, tailRank_68_32)
  | 1 => (baseRank_68_32, tailRank_68_32)
  | 2 => (baseRank_68_32, tailRank_68_32)
  | 3 => (baseRank_68_32, tailRank_68_32)
  | 4 => (baseRank_68_32, tailRank_68_32)
  | _ => (baseRank_68_32, tailRank_68_32)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 2)
  | 0, _ => rank_eq_68_32.symm
  | 1, _ => rank_eq_68_32.symm
  | 2, _ => rank_eq_68_32.symm
  | 3, _ => rank_eq_68_32.symm
  | 4, _ => rank_eq_68_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (238095, 31065496, 10487972, 4832020402)
  | 1 => (238095, 31065496, 10487972, 4832020402)
  | 2 => (238095, 31065496, 10487972, 4832020402)
  | 3 => (238095, 31065496, 10487972, 4832020402)
  | 4 => (238095, 31065496, 10487972, 4832020402)
  | _ => (238095, 31065496, 10487972, 4832020402)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 7) (b.u - 2)
  | 0, _ => groupStats_228_68_32.symm
  | 1, _ => groupStats_228_68_32.symm
  | 2, _ => groupStats_228_68_32.symm
  | 3, _ => groupStats_228_68_32.symm
  | 4, _ => groupStats_228_68_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 1481 2030 4434613 (323, 109, 54, 4200000) 11 7 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 7 2 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 153283⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 275, 5, 1564725, 2023960, 0, 0, 0⟩, ⟨1, 199, 3, 2023961, 2428573, 68364237726, 68132533440, 0⟩, ⟨2, 212, 3, 2428574, 2893539, 48105006975, 47863607949, 0⟩, ⟨2, 227, 3, 2893540, 3458242, 11695380955, 11448169055, 0⟩, ⟨2, 209, 2, 3458243, 4434613, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 12 7 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 7 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 344538⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 281, 5, 1695796, 2168564, 50895882240, 49572416838, 0⟩, ⟨1, 203, 3, 2168565, 2590577, 52990585632, 52629480452, 0⟩, ⟨2, 216, 3, 2590578, 3062265, 34133802610, 33892403981, 0⟩, ⟨3, 215, 3, 3062266, 3675750, 0, 0, 0⟩, ⟨1, 218, 2, 3675751, 4434613, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 13 7 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 7 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 344527⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 292, 5, 1826867, 2281774, 169689748790, 168541778429, 0⟩, ⟨1, 205, 3, 2281775, 2684717, 46266018433, 45905747519, 0⟩, ⟨2, 221, 3, 2684718, 3159652, 42680980955, 42429924904, 0⟩, ⟨3, 217, 3, 3159653, 3777903, 0, 0, 0⟩, ⟨1, 219, 2, 3777904, 4434613, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 14 7 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 7 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 344486⟩
  | 3 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨323, 109, 54, 4200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 292, 5, 1957938, 2449604, 60075695504, 58422347428, 0⟩, ⟨1, 212, 3, 2449605, 2868381, 48073006975, 47831611919, 0⟩, ⟨1, 226, 3, 2868382, 3375980, 9752985260, 9507723424, 0⟩, ⟨2, 222, 3, 3375981, 4072141, 0, 0, 0⟩, ⟨3, 220, 2, 4072142, 4434613, 0, 0, 0⟩]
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
  | 0 => (697632, 124615868, 46106788, 26286067340)
  | 1 => (233211, 29959270, 10267708, 4581454108)
  | 2 => (233211, 29959270, 10267708, 4581454108)
  | 3 => (233211, 29959270, 10267708, 4581454108)
  | _ => (697632, 124615868, 46106788, 26286067340)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 7) (b.u - 2)
  | 0, _ => groupStats_308_102_52.symm
  | 1, _ => groupStats_224_68_32.symm
  | 2, _ => groupStats_224_68_32.symm
  | 3, _ => groupStats_224_68_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 15 7 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 7 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 344475⟩
  | 3 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨323, 109, 54, 4200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 307, 5, 2089009, 2616480, 80921449700, 79266131204, 0⟩, ⟨1, 216, 3, 2616481, 3046497, 34069802610, 33828411921, 0⟩, ⟨1, 224, 3, 3046498, 3532542, 0, 0, 0⟩, ⟨2, 225, 3, 3532543, 4265278, 0, 0, 0⟩, ⟨3, 222, 2, 4265279, 4434613, 0, 0, 0⟩]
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
  | 0 => (694928, 123783036, 45923358, 26029555084)
  | 1 => (231990, 29685766, 10212642, 4520189212)
  | 2 => (231990, 29685766, 10212642, 4520189212)
  | 3 => (231990, 29685766, 10212642, 4520189212)
  | _ => (694928, 123783036, 45923358, 26029555084)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 7) (b.u - 2)
  | 0, _ => groupStats_307_102_52.symm
  | 1, _ => groupStats_223_68_32.symm
  | 2, _ => groupStats_223_68_32.symm
  | 3, _ => groupStats_223_68_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 16 7 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 16 7 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 344541⟩
  | 3 => ⟨239, 75, 34, 3200000, 344473⟩
  | _ => ⟨323, 109, 54, 4200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 310, 5, 2220080, 2748214, 12780649700, 11131772132, 0⟩, ⟨1, 222, 3, 2748215, 3187730, 23391389579, 23146150372, 0⟩, ⟨2, 217, 3, 3187731, 3706359, 0, 0, 0⟩, ⟨3, 228, 3, 3706360, 4434613, 0, 0, 0⟩]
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
  | 0 => (692224, 122952908, 45739928, 25774705788)
  | 1 => (230769, 29413483, 10157576, 4459470103)
  | 2 => (230769, 29413483, 10157576, 4459470103)
  | 3 => (230769, 29413483, 10157576, 4459470103)
  | _ => (692224, 122952908, 45739928, 25774705788)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 7) (b.u - 2)
  | 0, _ => groupStats_306_102_52.symm
  | 1, _ => groupStats_222_68_32.symm
  | 2, _ => groupStats_222_68_32.symm
  | 3, _ => groupStats_222_68_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 17 7 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 7 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 344562⟩
  | 3 => ⟨239, 75, 34, 3200000, 344458⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 278, 4, 2351151, 2793421, 81313603682, 80669777269, 0⟩, ⟨1, 224, 3, 2793422, 3230841, 26527380955, 26278328960, 0⟩, ⟨2, 217, 3, 3230842, 3735790, 0, 0, 0⟩, ⟨3, 229, 3, 3735791, 4434613, 0, 0, 0⟩]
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
  | 0 => (463680, 75035821, 25857482, 14443140145)
  | 1 => (229548, 29142421, 10102510, 4399294339)
  | 2 => (229548, 29142421, 10102510, 4399294339)
  | 3 => (229548, 29142421, 10102510, 4399294339)
  | _ => (463680, 75035821, 25857482, 14443140145)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 7) (b.u - 2)
  | 0, _ => groupStats_282_86_41.symm
  | 1, _ => groupStats_221_68_32.symm
  | 2, _ => groupStats_221_68_32.symm
  | 3, _ => groupStats_221_68_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 18 7 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 18 7 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 344517⟩
  | 3 => ⟨239, 75, 34, 3200000, 344768⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 282, 4, 2482222, 2974033, 77911315608, 76994745828, 0⟩, ⟨1, 223, 3, 2974034, 3437462, 4373798255, 4134362791, 0⟩, ⟨2, 222, 3, 3437463, 4040813, 0, 0, 0⟩, ⟨3, 201, 2, 4040814, 4434613, 52607650140, 52462229040, 0⟩]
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
  | 0 => (461748, 74490997, 25747141, 14289499777)
  | 1 => (228327, 28872580, 10047444, 4339659478)
  | 2 => (228327, 28872580, 10047444, 4339659478)
  | 3 => (228327, 28872580, 10047444, 4339659478)
  | _ => (461748, 74490997, 25747141, 14289499777)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 7) (b.u - 2)
  | 0, _ => groupStats_281_86_41.symm
  | 1, _ => groupStats_220_68_32.symm
  | 2, _ => groupStats_220_68_32.symm
  | 3, _ => groupStats_220_68_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 19 7 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 19 7 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 344517⟩
  | 2 => ⟨239, 75, 34, 3200000, 344754⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 220, 3, 2613293, 3119849, 39736985260, 39488003534, 0⟩, ⟨0, 226, 3, 3119850, 3556594, 0, 0, 0⟩, ⟨1, 224, 3, 3556595, 4176394, 0, 0, 0⟩, ⟨2, 203, 2, 4176395, 4434613, 40886050140, 40742083251, 0⟩]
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
  | 0 => (baseRank_68_32, tailRank_68_32)
  | 1 => (baseRank_68_32, tailRank_68_32)
  | 2 => (baseRank_68_32, tailRank_68_32)
  | _ => (baseRank_68_32, tailRank_68_32)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 2)
  | 0, _ => rank_eq_68_32.symm
  | 1, _ => rank_eq_68_32.symm
  | 2, _ => rank_eq_68_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (227106, 28603960, 9992378, 4280563078)
  | 1 => (227106, 28603960, 9992378, 4280563078)
  | 2 => (227106, 28603960, 9992378, 4280563078)
  | _ => (227106, 28603960, 9992378, 4280563078)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 7) (b.u - 2)
  | 0, _ => groupStats_219_68_32.symm
  | 1, _ => groupStats_219_68_32.symm
  | 2, _ => groupStats_219_68_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 20 7 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 7 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 229823⟩
  | 2 => ⟨239, 75, 34, 3200000, 344498⟩
  | 3 => ⟨239, 75, 34, 3200000, 344723⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 221, 3, 2744364, 3263764, 21100193911, 20856958760, 0⟩, ⟨1, 217, 3, 3263765, 3638132, 0, 0, 0⟩, ⟨2, 226, 3, 3638133, 4263068, 0, 0, 0⟩, ⟨3, 205, 2, 4263069, 4434613, 45513244260, 45366368949, 0⟩]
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
  | 0 => (225885, 28336561, 9937312, 4222002697)
  | 1 => (225885, 28336561, 9937312, 4222002697)
  | 2 => (225885, 28336561, 9937312, 4222002697)
  | 3 => (225885, 28336561, 9937312, 4222002697)
  | _ => (225885, 28336561, 9937312, 4222002697)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 7) (b.u - 2)
  | 0, _ => groupStats_218_68_32.symm
  | 1, _ => groupStats_218_68_32.symm
  | 2, _ => groupStats_218_68_32.symm
  | 3, _ => groupStats_218_68_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 21 7 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 7 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 229804⟩
  | 2 => ⟨239, 75, 34, 3200000, 344794⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 225, 3, 2875435, 3445177, 6978589579, 6735386585, 0⟩, ⟨1, 221, 3, 3445178, 3940544, 0, 0, 0⟩, ⟨2, 199, 2, 3940545, 4434613, 47980456020, 47837943342, 0⟩]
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
  | 0 => (baseRank_68_32, tailRank_68_32)
  | 1 => (baseRank_68_32, tailRank_68_32)
  | 2 => (baseRank_68_32, tailRank_68_32)
  | _ => (baseRank_68_32, tailRank_68_32)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 2)
  | 0, _ => rank_eq_68_32.symm
  | 1, _ => rank_eq_68_32.symm
  | 2, _ => rank_eq_68_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (224664, 28070383, 9882246, 4163975893)
  | 1 => (224664, 28070383, 9882246, 4163975893)
  | 2 => (224664, 28070383, 9882246, 4163975893)
  | _ => (224664, 28070383, 9882246, 4163975893)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 7) (b.u - 2)
  | 0, _ => groupStats_217_68_32.symm
  | 1, _ => groupStats_217_68_32.symm
  | 2, _ => groupStats_217_68_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 22 7 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 7 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 68307⟩
  | 2 => ⟨239, 75, 34, 3200000, 344768⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 229, 3, 3006506, 3594575, 2389506975, 2034679491, 0⟩, ⟨1, 224, 3, 3594576, 4130922, 0, 0, 0⟩, ⟨2, 202, 2, 4130923, 4434613, 38572453080, 38429940402, 0⟩]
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
  | 0 => (baseRank_68_32, tailRank_68_32)
  | 1 => (baseRank_68_32, tailRank_68_32)
  | 2 => (baseRank_68_32, tailRank_68_32)
  | _ => (baseRank_68_32, tailRank_68_32)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 2)
  | 0, _ => rank_eq_68_32.symm
  | 1, _ => rank_eq_68_32.symm
  | 2, _ => rank_eq_68_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (223443, 27805426, 9827180, 4106480224)
  | 1 => (223443, 27805426, 9827180, 4106480224)
  | 2 => (223443, 27805426, 9827180, 4106480224)
  | _ => (223443, 27805426, 9827180, 4106480224)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 7) (b.u - 2)
  | 0, _ => groupStats_216_68_32.symm
  | 1, _ => groupStats_216_68_32.symm
  | 2, _ => groupStats_216_68_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 23 7 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 7 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 20458⟩
  | 2 => ⟨239, 75, 34, 3200000, 344750⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 303, 4, 3137577, 3635426, 13616278178, 12296855522, 0⟩, ⟨1, 205, 2, 3635427, 4164236, 94559626620, 94399663410, 0⟩, ⟨2, 203, 2, 4164237, 4434613, 40886050140, 40742083251, 0⟩]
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
  | 0 => (673296, 117217724, 44455918, 24036869324)
  | 1 => (222222, 27541690, 9772114, 4049513248)
  | 2 => (222222, 27541690, 9772114, 4049513248)
  | _ => (673296, 117217724, 44455918, 24036869324)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 7) (b.u - 2)
  | 0, _ => groupStats_299_102_52.symm
  | 1, _ => groupStats_215_68_32.symm
  | 2, _ => groupStats_215_68_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 24 7 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 7 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 101843⟩
  | 1 => ⟨323, 109, 54, 4200000, 152732⟩
  | 2 => ⟨239, 75, 34, 3200000, 344768⟩
  | _ => ⟨323, 109, 54, 4200000, 101843⟩
private def bonds : List AQInterval := [⟨0, 302, 4, 3268648, 3581990, 24693857150, 23840811340, 0⟩, ⟨1, 295, 4, 3581991, 4042467, 0, 0, 0⟩, ⟨2, 201, 2, 4042468, 4434613, 52607650140, 52462229040, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_109_54, tailRank_109_54)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_109_54.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_323_109_54.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_102_52, tailRank_102_52)
  | 1 => (baseRank_102_52, tailRank_102_52)
  | 2 => (baseRank_68_32, tailRank_68_32)
  | _ => (baseRank_102_52, tailRank_102_52)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 2)
  | 0, _ => rank_eq_102_52.symm
  | 1, _ => rank_eq_102_52.symm
  | 2, _ => rank_eq_68_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (670592, 116409228, 44272488, 23795129020)
  | 1 => (670592, 116409228, 44272488, 23795129020)
  | 2 => (221001, 27279175, 9717048, 3993072523)
  | _ => (670592, 116409228, 44272488, 23795129020)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 7) (b.u - 2)
  | 0, _ => groupStats_298_102_52.symm
  | 1, _ => groupStats_298_102_52.symm
  | 2, _ => groupStats_214_68_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 25 7 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 7 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p25

namespace p26
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 68055⟩
  | 1 => ⟨323, 109, 54, 4200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | 3 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 68055⟩
private def bonds : List AQInterval := [⟨0, 302, 4, 3399719, 3524754, 23849657150, 22996691137, 0⟩, ⟨1, 311, 4, 3524755, 3872230, 0, 0, 0⟩, ⟨2, 210, 2, 3872231, 4421238, 89804417809, 89641546574, 0⟩, ⟨3, 224, 2, 4421239, 4434613, 73628394494, 73458274039, 0⟩]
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
  | 0 => (baseRank_102_52, tailRank_102_52)
  | 1 => (baseRank_102_52, tailRank_102_52)
  | 2 => (baseRank_68_32, tailRank_68_32)
  | 3 => (baseRank_68_32, tailRank_68_32)
  | _ => (baseRank_102_52, tailRank_102_52)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 2)
  | 0, _ => rank_eq_102_52.symm
  | 1, _ => rank_eq_102_52.symm
  | 2, _ => rank_eq_68_32.symm
  | 3, _ => rank_eq_68_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (667888, 115603436, 44089058, 23555003004)
  | 1 => (667888, 115603436, 44089058, 23555003004)
  | 2 => (219780, 27017881, 9661982, 3937155607)
  | 3 => (219780, 27017881, 9661982, 3937155607)
  | _ => (667888, 115603436, 44089058, 23555003004)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 26) (b.w - 7) (b.u - 2)
  | 0, _ => groupStats_297_102_52.symm
  | 1, _ => groupStats_297_102_52.symm
  | 2, _ => groupStats_213_68_32.symm
  | 3, _ => groupStats_213_68_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 26 7 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 26 7 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p26

namespace p27
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1572⟩
  | 1 => ⟨323, 109, 54, 4200000, 20495⟩
  | 2 => ⟨239, 75, 34, 3200000, 344747⟩
  | _ => ⟨323, 109, 54, 4200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 311, 4, 3530790, 3821989, 0, 0, 0⟩, ⟨1, 274, 3, 3821990, 4334245, 211594563180, 211004144780, 0⟩, ⟨2, 205, 2, 4334246, 4434613, 29164450140, 29021937462, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_109_54, tailRank_109_54)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_109_54.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_323_109_54.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_102_52, tailRank_102_52)
  | 1 => (baseRank_102_52, tailRank_102_52)
  | 2 => (baseRank_68_32, tailRank_68_32)
  | _ => (baseRank_102_52, tailRank_102_52)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 2)
  | 0, _ => rank_eq_102_52.symm
  | 1, _ => rank_eq_102_52.symm
  | 2, _ => rank_eq_68_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (665184, 114800348, 43905628, 23316485868)
  | 1 => (665184, 114800348, 43905628, 23316485868)
  | 2 => (218559, 26757808, 9606916, 3881760058)
  | _ => (665184, 114800348, 43905628, 23316485868)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 27) (b.w - 7) (b.u - 2)
  | 0, _ => groupStats_296_102_52.symm
  | 1, _ => groupStats_296_102_52.symm
  | 2, _ => groupStats_212_68_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 27 7 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 27 7 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p27

namespace p28
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 152481⟩
  | 1 => ⟨239, 75, 34, 3200000, 229966⟩
  | _ => ⟨323, 109, 54, 4200000, 152481⟩
private def bonds : List AQInterval := [⟨0, 316, 4, 3661861, 4116148, 0, 0, 0⟩, ⟨1, 201, 2, 4116149, 4434613, 52607650140, 52462229040, 0⟩]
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
  | 0 => (662480, 113999964, 43722198, 23079572204)
  | 1 => (217338, 26498956, 9551850, 3826883434)
  | _ => (662480, 113999964, 43722198, 23079572204)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 28) (b.w - 7) (b.u - 2)
  | 0, _ => groupStats_295_102_52.symm
  | 1, _ => groupStats_211_68_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 28 7 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 28 7 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p28

namespace p29
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 344767⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 275, 3, 3792932, 4307928, 23932986656, 23525938189, 0⟩, ⟨1, 204, 2, 4307929, 4434613, 26850853080, 26709794613, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_88_43, tailRank_88_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_88_43, tailRank_88_43)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_88_43.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_284_88_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_81_41, tailRank_81_41)
  | 1 => (baseRank_68_32, tailRank_68_32)
  | _ => (baseRank_81_41, tailRank_81_41)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 2)
  | 0, _ => rank_eq_81_41.symm
  | 1, _ => rank_eq_68_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (371091, 54581660, 19482995, 9517275880)
  | 1 => (216117, 26241325, 9496784, 3772523293)
  | _ => (371091, 54581660, 19482995, 9517275880)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 29) (b.w - 7) (b.u - 2)
  | 0, _ => groupStats_255_81_41.symm
  | 1, _ => groupStats_210_68_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 29 7 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 29 7 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p29

namespace p30
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 287, 3, 3924003, 4236885, 164651455892, 164097417778, 0⟩, ⟨1, 217, 2, 4236886, 4434613, 73241209025, 73076905414, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_100_47, tailRank_100_47)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_100_47, tailRank_100_47)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_100_47.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_305_100_47.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_93_45, tailRank_93_45)
  | 1 => (baseRank_68_32, tailRank_68_32)
  | _ => (baseRank_93_45, tailRank_93_45)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 2)
  | 0, _ => rank_eq_93_45.symm
  | 1, _ => rank_eq_68_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (517293, 82730816, 31123807, 15598583854)
  | 1 => (214896, 25984915, 9441718, 3718677193)
  | _ => (517293, 82730816, 31123807, 15598583854)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 30) (b.w - 7) (b.u - 2)
  | 0, _ => groupStats_275_93_45.symm
  | 1, _ => groupStats_209_68_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 30 7 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 30 7 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p30

namespace p31
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 293, 3, 4055074, 4434613, 146619433195, 146058621467, 0⟩]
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
  | 0 => (baseRank_93_45, tailRank_93_45)
  | _ => (baseRank_93_45, tailRank_93_45)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 2)
  | 0, _ => rank_eq_93_45.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (515039, 82110966, 30984496, 15428125104)
  | _ => (515039, 82110966, 30984496, 15428125104)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 31) (b.w - 7) (b.u - 2)
  | 0, _ => groupStats_274_93_45.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 1481 2030 4434613 (323, 109, 54, 4200000) 31 7 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 31 7 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 298, 3, 4186145, 4434613, 238033397420, 237374673185, 0⟩]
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
  | 0 => (651664, 110825468, 42988478, 22147844108)
  | _ => (651664, 110825468, 42988478, 22147844108)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 32) (b.w - 7) (b.u - 2)
  | 0, _ => groupStats_291_102_52.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 1481 2030 4434613 (323, 109, 54, 4200000) 32 7 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 32 7 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p32

namespace p33
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 301, 3, 4317216, 4434613, 192606197420, 191951767137, 0⟩]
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
  | 0 => (648960, 110038604, 42805048, 21918866684)
  | _ => (648960, 110038604, 42805048, 21918866684)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 33) (b.w - 7) (b.u - 2)
  | 0, _ => groupStats_290_102_52.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 1481 2030 4434613 (323, 109, 54, 4200000) 33 7 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 33 7 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p33

theorem choose (d : Nat) (hd : 7 - 2 ≤ d) (hdHi : d ≤ 33)
    (hLive : lamStartExact d 7 1481 2030 ≤ 4434613) : HasBook d 7 2 := by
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
  | 26 => exact p26.offer
  | 27 => exact p27.offer
  | 28 => exact p28.offer
  | 29 => exact p29.offer
  | 30 => exact p30.offer
  | 31 => exact p31.offer
  | 32 => exact p32.offer
  | 33 => exact p33.offer
  | _ + 34 => omega

end R7H2

end Koala7000.Anchor25QCert.UpperLow7040

end BundlePiece1

section BundlePiece2

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.UpperLow7040

namespace R7H3

namespace p4
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 13768⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 13768⟩
private def bonds : List AQInterval := [⟨0, 264, 7, 516157, 1094693, 36063789580, 33753643404, 0⟩, ⟨1, 197, 4, 1094694, 1470357, 27832812218, 27516609658, 0⟩, ⟨1, 208, 4, 1470358, 1864830, 0, 0, 0⟩, ⟨1, 183, 1, 1864831, 4434613, 362819000869, 362694933605, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 4 7 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 4 7 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p4

namespace p5
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 30448⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 344514⟩
  | 3 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨300, 93, 43, 3200000, 30448⟩
private def bonds : List AQInterval := [⟨0, 248, 6, 647228, 1199404, 0, 0, 0⟩, ⟨1, 200, 4, 1199405, 1588414, 30367194780, 30043754910, 0⟩, ⟨2, 200, 4, 1588415, 1993093, 0, 0, 0⟩, ⟨3, 185, 2, 1993094, 3443383, 106289505185, 106039964620, 0⟩, ⟨3, 240, 3, 3443384, 4434613, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 5 7 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 5 7 3 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p5

namespace p6
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 2151⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 344485⟩
  | 3 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨300, 93, 43, 3200000, 2151⟩
private def bonds : List AQInterval := [⟨0, 246, 5, 778299, 1374443, 160327610085, 159517722939, 0⟩, ⟨1, 206, 4, 1374444, 1769553, 12767183229, 12441341112, 0⟩, ⟨2, 205, 4, 1769554, 2231963, 0, 0, 0⟩, ⟨3, 189, 1, 2231964, 4434613, 359874995085, 359748996813, 0⟩]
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
  | 0 => (485604, 81512100, 27075744, 16330631280)
  | 1 => (243200, 32342256, 10697312, 5136646352)
  | 2 => (243200, 32342256, 10697312, 5136646352)
  | 3 => (243200, 32342256, 10697312, 5136646352)
  | _ => (485604, 81512100, 27075744, 16330631280)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 6) (b.w - 7) (b.u - 3)
  | 0, _ => groupStats_294_86_40.symm
  | 1, _ => groupStats_233_68_31.symm
  | 2, _ => groupStats_233_68_31.symm
  | 3, _ => groupStats_233_68_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 6 7 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 6 7 3 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p6

namespace p7
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 344478⟩
  | _ => ⟨239, 75, 34, 3200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 201, 4, 909370, 1516913, 53957566041, 53619790104, 0⟩, ⟨1, 210, 4, 1516914, 1892348, 0, 0, 0⟩, ⟨2, 208, 4, 1892349, 2373949, 0, 0, 0⟩, ⟨0, 189, 2, 2373950, 4082752, 34312638654, 34072027718, 0⟩, ⟨0, 244, 3, 4082753, 4434613, 0, 0, 0⟩]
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
  | 0 => (baseRank_68_31, tailRank_68_31)
  | 1 => (baseRank_68_31, tailRank_68_31)
  | 2 => (baseRank_68_31, tailRank_68_31)
  | _ => (baseRank_68_31, tailRank_68_31)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 3)
  | 0, _ => rank_eq_68_31.symm
  | 1, _ => rank_eq_68_31.symm
  | 2, _ => rank_eq_68_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (241984, 32058928, 10642576, 5070630928)
  | 1 => (241984, 32058928, 10642576, 5070630928)
  | 2 => (241984, 32058928, 10642576, 5070630928)
  | _ => (241984, 32058928, 10642576, 5070630928)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 7) (b.w - 7) (b.u - 3)
  | 0, _ => groupStats_232_68_31.symm
  | 1, _ => groupStats_232_68_31.symm
  | 2, _ => groupStats_232_68_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 7 7 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 7 7 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p7

namespace p8
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 344491⟩
  | 3 => ⟨239, 75, 34, 3200000, 344520⟩
  | _ => ⟨239, 75, 34, 3200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 206, 4, 1040441, 1631345, 42046809300, 41568884820, 0⟩, ⟨1, 207, 4, 1631346, 1956968, 0, 0, 0⟩, ⟨2, 209, 4, 1956969, 2429696, 0, 0, 0⟩, ⟨3, 205, 3, 2429697, 3146606, 29586637726, 29359744286, 0⟩, ⟨0, 210, 2, 3146607, 4434613, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 8 7 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 8 7 3 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p8

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 344533⟩
  | 2 => ⟨239, 75, 34, 3200000, 344473⟩
  | 3 => ⟨239, 75, 34, 3200000, 344512⟩
  | 4 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 208, 4, 1171512, 1751752, 22590809300, 22115298580, 0⟩, ⟨1, 203, 4, 1751753, 2109055, 0, 0, 0⟩, ⟨2, 213, 4, 2109056, 2592275, 0, 0, 0⟩, ⟨3, 208, 3, 2592276, 3309382, 14021837726, 13796875294, 0⟩, ⟨4, 212, 2, 3309383, 4434613, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 5 book 1481 2030 4434613 (323, 109, 54, 4200000) 9 7 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 9 7 3 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 153287⟩
  | 2 => ⟨239, 75, 34, 3200000, 153379⟩
  | 3 => ⟨239, 75, 34, 3200000, 344513⟩
  | 4 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 212, 4, 1302583, 1888984, 3134809300, 2661712340, 0⟩, ⟨1, 207, 4, 1888985, 2293979, 0, 0, 0⟩, ⟨2, 209, 4, 2293980, 2774233, 0, 0, 0⟩, ⟨3, 211, 3, 2774234, 3506511, 0, 0, 0⟩, ⟨4, 213, 2, 3506512, 4434613, 0, 0, 0⟩]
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
  | 0 => (238336, 31216240, 10478368, 4875967568)
  | 1 => (238336, 31216240, 10478368, 4875967568)
  | 2 => (238336, 31216240, 10478368, 4875967568)
  | 3 => (238336, 31216240, 10478368, 4875967568)
  | 4 => (238336, 31216240, 10478368, 4875967568)
  | _ => (238336, 31216240, 10478368, 4875967568)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 7) (b.u - 3)
  | 0, _ => groupStats_229_68_31.symm
  | 1, _ => groupStats_229_68_31.symm
  | 2, _ => groupStats_229_68_31.symm
  | 3, _ => groupStats_229_68_31.symm
  | 4, _ => groupStats_229_68_31.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 1481 2030 4434613 (323, 109, 54, 4200000) 10 7 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 7 3 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 229785⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 344515⟩
  | 4 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 273, 5, 1433654, 1953917, 1033944510, 0, 0⟩, ⟨1, 197, 3, 1953918, 2360936, 77743433319, 77508815847, 0⟩, ⟨2, 210, 3, 2360937, 2837129, 37026615731, 36790067251, 0⟩, ⟨3, 212, 3, 2837130, 3481063, 0, 0, 0⟩, ⟨4, 215, 2, 3481064, 4434613, 0, 0, 0⟩]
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
  | 0 => (baseRank_86_40, tailRank_86_40)
  | 1 => (baseRank_68_31, tailRank_68_31)
  | 2 => (baseRank_68_31, tailRank_68_31)
  | 3 => (baseRank_68_31, tailRank_68_31)
  | 4 => (baseRank_68_31, tailRank_68_31)
  | _ => (baseRank_86_40, tailRank_86_40)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 3)
  | 0, _ => rank_eq_86_40.symm
  | 1, _ => rank_eq_68_31.symm
  | 2, _ => rank_eq_68_31.symm
  | 3, _ => rank_eq_68_31.symm
  | 4, _ => rank_eq_68_31.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (475969, 78698680, 26526139, 15509093370)
  | 1 => (237120, 30937776, 10423632, 4812199312)
  | 2 => (237120, 30937776, 10423632, 4812199312)
  | 3 => (237120, 30937776, 10423632, 4812199312)
  | 4 => (237120, 30937776, 10423632, 4812199312)
  | _ => (475969, 78698680, 26526139, 15509093370)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 7) (b.u - 3)
  | 0, _ => groupStats_289_86_40.symm
  | 1, _ => groupStats_228_68_31.symm
  | 2, _ => groupStats_228_68_31.symm
  | 3, _ => groupStats_228_68_31.symm
  | 4, _ => groupStats_228_68_31.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 1481 2030 4434613 (323, 109, 54, 4200000) 11 7 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 7 3 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 229771⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 344552⟩
  | 4 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 277, 5, 1564725, 2032130, 75164682240, 73838205990, 0⟩, ⟨1, 199, 3, 2032131, 2440123, 60716237726, 60485482270, 0⟩, ⟨2, 212, 3, 2440124, 2911385, 40137006975, 39896596479, 0⟩, ⟨3, 212, 3, 2911386, 3488950, 0, 0, 0⟩, ⟨4, 216, 2, 3488951, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_100_47, tailRank_100_47)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_100_47, tailRank_100_47)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_100_47.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_305_100_47.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_93_44, tailRank_93_44)
  | 1 => (baseRank_68_31, tailRank_68_31)
  | 2 => (baseRank_68_31, tailRank_68_31)
  | 3 => (baseRank_68_31, tailRank_68_31)
  | 4 => (baseRank_68_31, tailRank_68_31)
  | _ => (baseRank_93_44, tailRank_93_44)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 3)
  | 0, _ => rank_eq_93_44.symm
  | 1, _ => rank_eq_68_31.symm
  | 2, _ => rank_eq_68_31.symm
  | 3, _ => rank_eq_68_31.symm
  | 4, _ => rank_eq_68_31.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (556875, 94105500, 33540825, 18850003500)
  | 1 => (235904, 30660528, 10368896, 4748986768)
  | 2 => (235904, 30660528, 10368896, 4748986768)
  | 3 => (235904, 30660528, 10368896, 4748986768)
  | 4 => (235904, 30660528, 10368896, 4748986768)
  | _ => (556875, 94105500, 33540825, 18850003500)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 7) (b.u - 3)
  | 0, _ => groupStats_293_93_44.symm
  | 1, _ => groupStats_227_68_31.symm
  | 2, _ => groupStats_227_68_31.symm
  | 3, _ => groupStats_227_68_31.symm
  | 4, _ => groupStats_227_68_31.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 1481 2030 4434613 (323, 109, 54, 4200000) 12 7 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 7 3 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 344518⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 281, 5, 1695796, 2182412, 31964682240, 30643565490, 0⟩, ⟨1, 203, 3, 2182413, 2604275, 34793374279, 34434526691, 0⟩, ⟨2, 219, 3, 2604276, 3081409, 31096989579, 30850794396, 0⟩, ⟨3, 216, 3, 3081410, 3723007, 0, 0, 0⟩, ⟨1, 218, 2, 3723008, 4434613, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 13 7 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 7 3 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 344529⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 292, 5, 1826867, 2219835, 169689748790, 168541778429, 0⟩, ⟨1, 204, 3, 2219836, 2637370, 38898997061, 38539640118, 0⟩, ⟨2, 220, 3, 2637371, 3104940, 32709785260, 32461675346, 0⟩, ⟨3, 216, 3, 3104941, 3692151, 0, 0, 0⟩, ⟨1, 219, 2, 3692152, 4434613, 122306785870, 122127202523, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 14 7 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 7 3 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 344487⟩
  | 3 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨323, 109, 54, 4200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 292, 5, 1957938, 2449604, 60075695504, 58422347428, 0⟩, ⟨1, 212, 3, 2449605, 2869873, 40105006975, 39864600449, 0⟩, ⟨1, 226, 3, 2869874, 3376878, 1656985260, 1412727834, 0⟩, ⟨2, 222, 3, 3376879, 4074321, 0, 0, 0⟩, ⟨3, 220, 2, 4074322, 4434613, 0, 0, 0⟩]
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
  | 0 => (697632, 124615868, 46106788, 26286067340)
  | 1 => (232256, 29836080, 10204688, 4562659088)
  | 2 => (232256, 29836080, 10204688, 4562659088)
  | 3 => (232256, 29836080, 10204688, 4562659088)
  | _ => (697632, 124615868, 46106788, 26286067340)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 7) (b.u - 3)
  | 0, _ => groupStats_308_102_51.symm
  | 1, _ => groupStats_224_68_31.symm
  | 2, _ => groupStats_224_68_31.symm
  | 3, _ => groupStats_224_68_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 15 7 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 7 3 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 344497⟩
  | 3 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨323, 109, 54, 4200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 307, 5, 2089009, 2616480, 80921449700, 79266131204, 0⟩, ⟨1, 219, 3, 2616481, 3038420, 30860189579, 30614023774, 0⟩, ⟨1, 224, 3, 3038421, 3516285, 0, 0, 0⟩, ⟨2, 224, 3, 3516286, 4231451, 0, 0, 0⟩, ⟨3, 222, 2, 4231452, 4434613, 0, 0, 0⟩]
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
  | 0 => (694928, 123783036, 45923358, 26029555084)
  | 1 => (231040, 29563696, 10149952, 4501645072)
  | 2 => (231040, 29563696, 10149952, 4501645072)
  | 3 => (231040, 29563696, 10149952, 4501645072)
  | _ => (694928, 123783036, 45923358, 26029555084)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 7) (b.u - 3)
  | 0, _ => groupStats_307_102_51.symm
  | 1, _ => groupStats_223_68_31.symm
  | 2, _ => groupStats_223_68_31.symm
  | 3, _ => groupStats_223_68_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 16 7 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 16 7 3 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 344541⟩
  | 3 => ⟨239, 75, 34, 3200000, 344473⟩
  | _ => ⟨323, 109, 54, 4200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 310, 5, 2220080, 2748214, 12780649700, 11131772132, 0⟩, ⟨1, 222, 3, 2748215, 3188038, 15295389579, 15051154782, 0⟩, ⟨2, 217, 3, 3188039, 3706788, 0, 0, 0⟩, ⟨3, 228, 3, 3706789, 4434613, 0, 0, 0⟩]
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
  | 0 => (692224, 122952908, 45739928, 25774705788)
  | 1 => (229824, 29292528, 10095216, 4441174608)
  | 2 => (229824, 29292528, 10095216, 4441174608)
  | 3 => (229824, 29292528, 10095216, 4441174608)
  | _ => (692224, 122952908, 45739928, 25774705788)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 7) (b.u - 3)
  | 0, _ => groupStats_306_102_51.symm
  | 1, _ => groupStats_222_68_31.symm
  | 2, _ => groupStats_222_68_31.symm
  | 3, _ => groupStats_222_68_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 17 7 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 7 3 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 344532⟩
  | 3 => ⟨239, 75, 34, 3200000, 344763⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 279, 4, 2351151, 2829696, 70023994947, 69378101355, 0⟩, ⟨1, 225, 3, 2829697, 3289069, 19880976665, 19631046109, 0⟩, ⟨2, 219, 3, 3289070, 3847035, 0, 0, 0⟩, ⟨3, 199, 2, 3847036, 4434613, 59481250140, 59334976284, 0⟩]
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
  | 0 => (462480, 74840826, 25756692, 14405693170)
  | 1 => (228608, 29022576, 10040480, 4381245264)
  | 2 => (228608, 29022576, 10040480, 4381245264)
  | 3 => (228608, 29022576, 10040480, 4381245264)
  | _ => (462480, 74840826, 25756692, 14405693170)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 7) (b.u - 3)
  | 0, _ => groupStats_282_86_40.symm
  | 1, _ => groupStats_221_68_31.symm
  | 2, _ => groupStats_221_68_31.symm
  | 3, _ => groupStats_221_68_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 18 7 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 18 7 3 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 344521⟩
  | 3 => ⟨239, 75, 34, 3200000, 344741⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 283, 4, 2482222, 3000864, 58791315608, 57877117903, 0⟩, ⟨1, 223, 3, 3000865, 3446943, 0, 0, 0⟩, ⟨2, 222, 3, 3446944, 4049570, 0, 0, 0⟩, ⟨3, 202, 2, 4049571, 4434613, 50073247200, 49926973344, 0⟩]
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
  | 0 => (460553, 74297412, 25646771, 14252450422)
  | 1 => (227392, 28753840, 9985744, 4321854608)
  | 2 => (227392, 28753840, 9985744, 4321854608)
  | 3 => (227392, 28753840, 9985744, 4321854608)
  | _ => (460553, 74297412, 25646771, 14252450422)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 7) (b.u - 3)
  | 0, _ => groupStats_281_86_40.symm
  | 1, _ => groupStats_220_68_31.symm
  | 2, _ => groupStats_220_68_31.symm
  | 3, _ => groupStats_220_68_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 19 7 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 19 7 3 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 344494⟩
  | 2 => ⟨239, 75, 34, 3200000, 344729⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 221, 3, 2613293, 3135224, 32940180955, 32690333372, 0⟩, ⟨0, 227, 3, 3135225, 3569443, 0, 0, 0⟩, ⟨1, 225, 3, 3569444, 4191504, 0, 0, 0⟩, ⟨2, 204, 2, 4191505, 4434613, 38399647200, 38254821600, 0⟩]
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
  | 0 => (baseRank_68_31, tailRank_68_31)
  | 1 => (baseRank_68_31, tailRank_68_31)
  | 2 => (baseRank_68_31, tailRank_68_31)
  | _ => (baseRank_68_31, tailRank_68_31)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 3)
  | 0, _ => rank_eq_68_31.symm
  | 1, _ => rank_eq_68_31.symm
  | 2, _ => rank_eq_68_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (226176, 28486320, 9931008, 4263000208)
  | 1 => (226176, 28486320, 9931008, 4263000208)
  | 2 => (226176, 28486320, 9931008, 4263000208)
  | _ => (226176, 28486320, 9931008, 4263000208)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 7) (b.u - 3)
  | 0, _ => groupStats_219_68_31.symm
  | 1, _ => groupStats_219_68_31.symm
  | 2, _ => groupStats_219_68_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 20 7 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 7 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 229829⟩
  | 2 => ⟨239, 75, 34, 3200000, 344487⟩
  | 3 => ⟨239, 75, 34, 3200000, 344709⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 221, 3, 2744364, 3283412, 13068193911, 12825955230, 0⟩, ⟨1, 217, 3, 3283413, 3676292, 0, 0, 0⟩, ⟨2, 227, 3, 3676293, 4308905, 0, 0, 0⟩, ⟨3, 206, 2, 4308906, 4434613, 26726047200, 26582669856, 0⟩]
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
  | 0 => (224960, 28220016, 9876272, 4204679632)
  | 1 => (224960, 28220016, 9876272, 4204679632)
  | 2 => (224960, 28220016, 9876272, 4204679632)
  | 3 => (224960, 28220016, 9876272, 4204679632)
  | _ => (224960, 28220016, 9876272, 4204679632)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 7) (b.u - 3)
  | 0, _ => groupStats_218_68_31.symm
  | 1, _ => groupStats_218_68_31.symm
  | 2, _ => groupStats_218_68_31.symm
  | 3, _ => groupStats_218_68_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 21 7 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 7 3 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 102310⟩
  | 2 => ⟨239, 75, 34, 3200000, 344766⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 225, 3, 2875435, 3453931, 0, 0, 0⟩, ⟨1, 221, 3, 3453932, 3945303, 0, 0, 0⟩, ⟨2, 200, 2, 3945304, 4434613, 45542053080, 45398675736, 0⟩]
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
  | 0 => (baseRank_68_31, tailRank_68_31)
  | 1 => (baseRank_68_31, tailRank_68_31)
  | 2 => (baseRank_68_31, tailRank_68_31)
  | _ => (baseRank_68_31, tailRank_68_31)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 3)
  | 0, _ => rank_eq_68_31.symm
  | 1, _ => rank_eq_68_31.symm
  | 2, _ => rank_eq_68_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (223744, 27954928, 9821536, 4146890448)
  | 1 => (223744, 27954928, 9821536, 4146890448)
  | 2 => (223744, 27954928, 9821536, 4146890448)
  | _ => (223744, 27954928, 9821536, 4146890448)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 7) (b.u - 3)
  | 0, _ => groupStats_217_68_31.symm
  | 1, _ => groupStats_217_68_31.symm
  | 2, _ => groupStats_217_68_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 22 7 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 7 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 344735⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 301, 4, 3006506, 3585975, 39763261228, 38441367059, 0⟩, ⟨1, 204, 2, 3585976, 4119357, 87014029560, 86856169656, 0⟩, ⟨2, 203, 2, 4119358, 4434613, 36134050140, 35990672796, 0⟩]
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
  | 0 => (676000, 118028924, 44639348, 24280229324)
  | 1 => (222528, 27691056, 9766800, 4089630224)
  | 2 => (222528, 27691056, 9766800, 4089630224)
  | _ => (676000, 118028924, 44639348, 24280229324)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 7) (b.u - 3)
  | 0, _ => groupStats_300_102_51.symm
  | 1, _ => groupStats_216_68_31.symm
  | 2, _ => groupStats_216_68_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 23 7 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 7 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨323, 109, 54, 4200000, 152807⟩
  | 2 => ⟨239, 75, 34, 3200000, 344772⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 302, 4, 3137577, 3567639, 28876150943, 27555285865, 0⟩, ⟨1, 269, 3, 3567640, 4054789, 309068153940, 308464853684, 0⟩, ⟨2, 201, 2, 4054790, 4434613, 47807650140, 47662824540, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_109_54, tailRank_109_54)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_109_54.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_323_109_54.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_102_51, tailRank_102_51)
  | 1 => (baseRank_102_51, tailRank_102_51)
  | 2 => (baseRank_68_31, tailRank_68_31)
  | _ => (baseRank_102_51, tailRank_102_51)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 3)
  | 0, _ => rank_eq_102_51.symm
  | 1, _ => rank_eq_102_51.symm
  | 2, _ => rank_eq_68_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (673296, 117217724, 44455918, 24036869324)
  | 1 => (673296, 117217724, 44455918, 24036869324)
  | 2 => (221312, 27428400, 9712064, 4032896528)
  | _ => (673296, 117217724, 44455918, 24036869324)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 7) (b.u - 3)
  | 0, _ => groupStats_299_102_51.symm
  | 1, _ => groupStats_299_102_51.symm
  | 2, _ => groupStats_215_68_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 24 7 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 7 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 68050⟩
  | 1 => ⟨323, 109, 54, 4200000, 30516⟩
  | 2 => ⟨239, 75, 34, 3200000, 344784⟩
  | _ => ⟨323, 109, 54, 4200000, 68050⟩
private def bonds : List AQInterval := [⟨0, 300, 4, 3268648, 3514477, 14815481509, 13973039966, 0⟩, ⟨1, 293, 4, 3514478, 3910578, 0, 0, 0⟩, ⟨2, 199, 2, 3910579, 4434613, 59481250140, 59334976284, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_109_54, tailRank_109_54)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_109_54.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_323_109_54.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_102_51, tailRank_102_51)
  | 1 => (baseRank_102_51, tailRank_102_51)
  | 2 => (baseRank_68_31, tailRank_68_31)
  | _ => (baseRank_102_51, tailRank_102_51)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 3)
  | 0, _ => rank_eq_102_51.symm
  | 1, _ => rank_eq_102_51.symm
  | 2, _ => rank_eq_68_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (670592, 116409228, 44272488, 23795129020)
  | 1 => (670592, 116409228, 44272488, 23795129020)
  | 2 => (220096, 27166960, 9657328, 3976686928)
  | _ => (670592, 116409228, 44272488, 23795129020)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 7) (b.u - 3)
  | 0, _ => groupStats_298_102_51.symm
  | 1, _ => groupStats_298_102_51.symm
  | 2, _ => groupStats_214_68_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 25 7 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 7 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p25

namespace p26
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨323, 109, 54, 4200000, 1572⟩
  | 2 => ⟨323, 109, 54, 4200000, 68153⟩
  | 3 => ⟨239, 75, 34, 3200000, 344749⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 302, 4, 3399719, 3473939, 0, 0, 0⟩, ⟨1, 309, 4, 3473940, 3744930, 0, 0, 0⟩, ⟨2, 272, 3, 3744931, 4251857, 263640953940, 263041947636, 0⟩, ⟨3, 204, 2, 4251858, 4434613, 38399647200, 38254821600, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_109_54, tailRank_109_54)
  | 2 => (baseRank_109_54, tailRank_109_54)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_109_54.symm
  | 2, _ => rank_eq_109_54.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | 2 => (830060, 155883420, 58598540, 34510707000)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_323_109_54.symm
  | 2, _ => groupStats_323_109_54.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_102_51, tailRank_102_51)
  | 1 => (baseRank_102_51, tailRank_102_51)
  | 2 => (baseRank_102_51, tailRank_102_51)
  | 3 => (baseRank_68_31, tailRank_68_31)
  | _ => (baseRank_102_51, tailRank_102_51)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 3)
  | 0, _ => rank_eq_102_51.symm
  | 1, _ => rank_eq_102_51.symm
  | 2, _ => rank_eq_102_51.symm
  | 3, _ => rank_eq_68_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (667888, 115603436, 44089058, 23555003004)
  | 1 => (667888, 115603436, 44089058, 23555003004)
  | 2 => (667888, 115603436, 44089058, 23555003004)
  | 3 => (218880, 26906736, 9602592, 3920998992)
  | _ => (667888, 115603436, 44089058, 23555003004)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 26) (b.w - 7) (b.u - 3)
  | 0, _ => groupStats_297_102_51.symm
  | 1, _ => groupStats_297_102_51.symm
  | 2, _ => groupStats_297_102_51.symm
  | 3, _ => groupStats_213_68_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 26 7 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 26 7 3 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p26

namespace p27
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1572⟩
  | 1 => ⟨323, 109, 54, 4200000, 20495⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 311, 4, 3530790, 3821989, 0, 0, 0⟩, ⟨1, 274, 3, 3821990, 4334245, 211594563180, 211004144780, 0⟩, ⟨2, 222, 2, 4334246, 4434613, 63266800286, 63100264741, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_109_54, tailRank_109_54)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_109_54.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_323_109_54.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_102_51, tailRank_102_51)
  | 1 => (baseRank_102_51, tailRank_102_51)
  | 2 => (baseRank_68_31, tailRank_68_31)
  | _ => (baseRank_102_51, tailRank_102_51)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 3)
  | 0, _ => rank_eq_102_51.symm
  | 1, _ => rank_eq_102_51.symm
  | 2, _ => rank_eq_68_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (665184, 114800348, 43905628, 23316485868)
  | 1 => (665184, 114800348, 43905628, 23316485868)
  | 2 => (217664, 26647728, 9547856, 3865830288)
  | _ => (665184, 114800348, 43905628, 23316485868)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 27) (b.w - 7) (b.u - 3)
  | 0, _ => groupStats_296_102_51.symm
  | 1, _ => groupStats_296_102_51.symm
  | 2, _ => groupStats_212_68_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 27 7 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 27 7 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p27

namespace p28
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 152481⟩
  | 1 => ⟨239, 75, 34, 3200000, 229946⟩
  | _ => ⟨323, 109, 54, 4200000, 152481⟩
private def bonds : List AQInterval := [⟨0, 316, 4, 3661861, 4116148, 0, 0, 0⟩, ⟨1, 202, 2, 4116149, 4434613, 50073247200, 49926973344, 0⟩]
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
  | 0 => (662480, 113999964, 43722198, 23079572204)
  | 1 => (216448, 26389936, 9493120, 3811178384)
  | _ => (662480, 113999964, 43722198, 23079572204)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 28) (b.w - 7) (b.u - 3)
  | 0, _ => groupStats_295_102_51.symm
  | 1, _ => groupStats_211_68_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 28 7 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 28 7 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p28

namespace p29
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 344738⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 275, 3, 3792932, 4307928, 23932986656, 23525938189, 0⟩, ⟨1, 205, 2, 4307929, 4434613, 24460450140, 24318521052, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_88_43, tailRank_88_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_88_43, tailRank_88_43)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_88_43.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_284_88_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_81_40, tailRank_81_40)
  | 1 => (baseRank_68_31, tailRank_68_31)
  | _ => (baseRank_81_40, tailRank_81_40)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 3)
  | 0, _ => rank_eq_81_40.symm
  | 1, _ => rank_eq_68_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (371091, 54581660, 19482995, 9517275880)
  | 1 => (215232, 26133360, 9438384, 3757040848)
  | _ => (371091, 54581660, 19482995, 9517275880)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 29) (b.w - 7) (b.u - 3)
  | 0, _ => groupStats_255_81_40.symm
  | 1, _ => groupStats_210_68_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 29 7 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 29 7 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p29

namespace p30
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 289, 3, 3924003, 4354529, 163854640740, 163294686135, 0⟩, ⟨1, 220, 2, 4354530, 4434613, 58476406106, 58312775410, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_100_47, tailRank_100_47)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_100_47, tailRank_100_47)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_100_47.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_305_100_47.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_93_44, tailRank_93_44)
  | 1 => (baseRank_68_31, tailRank_68_31)
  | _ => (baseRank_93_44, tailRank_93_44)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 3)
  | 0, _ => rank_eq_93_44.symm
  | 1, _ => rank_eq_68_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (516375, 82583250, 31039815, 15570833250)
  | 1 => (214016, 25878000, 9383648, 3703415248)
  | _ => (516375, 82583250, 31039815, 15570833250)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 30) (b.w - 7) (b.u - 3)
  | 0, _ => groupStats_275_93_44.symm
  | 1, _ => groupStats_209_68_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 30 7 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 30 7 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p30

namespace p31
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 294, 3, 4055074, 4434613, 142078625672, 141515390656, 0⟩]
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
  | 0 => (baseRank_93_44, tailRank_93_44)
  | _ => (baseRank_93_44, tailRank_93_44)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 3)
  | 0, _ => rank_eq_93_44.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (514125, 81964500, 30900870, 15400677000)
  | _ => (514125, 81964500, 30900870, 15400677000)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 31) (b.w - 7) (b.u - 3)
  | 0, _ => groupStats_274_93_44.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 1481 2030 4434613 (323, 109, 54, 4200000) 31 7 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 31 7 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 298, 3, 4186145, 4434613, 238033397420, 237374673185, 0⟩]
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
  | 0 => (651664, 110825468, 42988478, 22147844108)
  | _ => (651664, 110825468, 42988478, 22147844108)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 32) (b.w - 7) (b.u - 3)
  | 0, _ => groupStats_291_102_51.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 1481 2030 4434613 (323, 109, 54, 4200000) 32 7 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 32 7 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p32

namespace p33
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 302, 3, 4317216, 4434613, 198918788300, 198260140686, 0⟩]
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
  | 0 => (648960, 110038604, 42805048, 21918866684)
  | _ => (648960, 110038604, 42805048, 21918866684)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 33) (b.w - 7) (b.u - 3)
  | 0, _ => groupStats_290_102_51.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 1481 2030 4434613 (323, 109, 54, 4200000) 33 7 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 33 7 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p33

theorem choose (d : Nat) (hd : 7 - 3 ≤ d) (hdHi : d ≤ 33)
    (hLive : lamStartExact d 7 1481 2030 ≤ 4434613) : HasBook d 7 3 := by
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
  | 26 => exact p26.offer
  | 27 => exact p27.offer
  | 28 => exact p28.offer
  | 29 => exact p29.offer
  | 30 => exact p30.offer
  | 31 => exact p31.offer
  | 32 => exact p32.offer
  | 33 => exact p33.offer
  | _ + 34 => omega

end R7H3

end Koala7000.Anchor25QCert.UpperLow7040

end BundlePiece2

section BundlePiece3

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.UpperLow7040

namespace R8H1

namespace p7
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 68226⟩
  | 1 => ⟨239, 75, 34, 3200000, 344506⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 68226⟩
private def bonds : List AQInterval := [⟨0, 198, 4, 907339, 1564601, 0, 0, 0⟩, ⟨1, 191, 3, 1564602, 2077907, 75388233319, 75153908039, 0⟩, ⟨2, 206, 3, 2077908, 2614312, 36783406975, 36543412535, 0⟩, ⟨2, 203, 2, 2614313, 4434613, 128743718813, 128491392522, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 7 8 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 7 8 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p7

namespace p8
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 229765⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 239, 4, 1038410, 1596919, 81696048864, 80905230819, 0⟩, ⟨1, 192, 3, 1596920, 2105696, 76527428915, 76291213915, 0⟩, ⟨2, 206, 3, 2105697, 2632214, 36783406975, 36543412535, 0⟩, ⟨3, 192, 2, 2632215, 3903770, 34354181974, 34113565884, 0⟩, ⟨3, 242, 2, 3903771, 4434613, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 8 8 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 8 8 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p8

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 244, 4, 1169481, 1813679, 64886048864, 64098567604, 0⟩, ⟨1, 199, 3, 1813680, 2284721, 44592207244, 44232143988, 0⟩, ⟨1, 213, 3, 2284722, 2797529, 26808989579, 26563326376, 0⟩, ⟨2, 194, 2, 2797530, 4045363, 25430223562, 25190714601, 0⟩, ⟨2, 216, 2, 4045364, 4434613, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 9 8 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 9 8 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 6358⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨323, 109, 54, 4200000, 6358⟩
private def bonds : List AQInterval := [⟨0, 281, 5, 1300552, 1985239, 178546249700, 176881703336, 0⟩, ⟨1, 203, 3, 1985240, 2478196, 33151420120, 32917094840, 0⟩, ⟨1, 218, 3, 2478197, 2997766, 14415380955, 14167831605, 0⟩, ⟨2, 197, 2, 2997767, 4362819, 4680307601, 4443372927, 0⟩, ⟨2, 245, 2, 4362820, 4434613, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 10 8 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 8 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 20447⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 344527⟩
  | _ => ⟨323, 109, 54, 4200000, 20447⟩
private def bonds : List AQInterval := [⟨0, 278, 5, 1431623, 2130656, 111715849700, 110057620400, 0⟩, ⟨1, 207, 3, 2130657, 2622525, 38044202610, 37802318847, 0⟩, ⟨2, 208, 3, 2622526, 3207528, 0, 0, 0⟩, ⟨1, 215, 2, 3207529, 4434613, 135941980171, 135758442704, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 11 8 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 8 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 45470⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 344509⟩
  | 3 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨323, 109, 54, 4200000, 45470⟩
private def bonds : List AQInterval := [⟨0, 281, 5, 1562694, 2252529, 44885449700, 43233537464, 0⟩, ⟨1, 210, 3, 2252530, 2705025, 22812202610, 22572208567, 0⟩, ⟨2, 210, 3, 2705026, 3317635, 0, 0, 0⟩, ⟨3, 201, 2, 3317636, 4434613, 15495242276, 15256965873, 0⟩]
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
  | 0 => (693498, 124763782, 45407986, 26550226612)
  | 1 => (231455, 30029055, 10063830, 4648510685)
  | 2 => (231455, 30029055, 10063830, 4648510685)
  | 3 => (231455, 30029055, 10063830, 4648510685)
  | _ => (693498, 124763782, 45407986, 26550226612)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 8) (b.u - 1)
  | 0, _ => groupStats_311_101_53.symm
  | 1, _ => groupStats_227_67_33.symm
  | 2, _ => groupStats_227_67_33.symm
  | 3, _ => groupStats_227_67_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 12 8 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 8 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 20435⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 344515⟩
  | 3 => ⟨239, 75, 34, 3200000, 344421⟩
  | 4 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨323, 109, 54, 4200000, 20435⟩
private def bonds : List AQInterval := [⟨0, 292, 5, 1693765, 2283225, 0, 0, 0⟩, ⟨1, 210, 3, 2283226, 2718113, 22802602610, 22562609758, 0⟩, ⟨2, 210, 3, 2718114, 3303125, 0, 0, 0⟩, ⟨3, 223, 3, 3303126, 4056029, 0, 0, 0⟩, ⟨4, 222, 2, 4056030, 4434613, 0, 0, 0⟩]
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
  | 0 => (baseRank_101_53, tailRank_101_53)
  | 1 => (baseRank_67_33, tailRank_67_33)
  | 2 => (baseRank_67_33, tailRank_67_33)
  | 3 => (baseRank_67_33, tailRank_67_33)
  | 4 => (baseRank_67_33, tailRank_67_33)
  | _ => (baseRank_101_53, tailRank_101_53)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 1)
  | 0, _ => rank_eq_101_53.symm
  | 1, _ => rank_eq_67_33.symm
  | 2, _ => rank_eq_67_33.symm
  | 3, _ => rank_eq_67_33.symm
  | 4, _ => rank_eq_67_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (690846, 123939010, 45229860, 26293722520)
  | 1 => (230265, 29758925, 10010875, 4587191175)
  | 2 => (230265, 29758925, 10010875, 4587191175)
  | 3 => (230265, 29758925, 10010875, 4587191175)
  | 4 => (230265, 29758925, 10010875, 4587191175)
  | _ => (690846, 123939010, 45229860, 26293722520)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 8) (b.u - 1)
  | 0, _ => groupStats_310_101_53.symm
  | 1, _ => groupStats_226_67_33.symm
  | 2, _ => groupStats_226_67_33.symm
  | 3, _ => groupStats_226_67_33.symm
  | 4, _ => groupStats_226_67_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 1481 2030 4434613 (323, 109, 54, 4200000) 13 8 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 8 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 344496⟩
  | 3 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 270, 4, 1824836, 2457435, 87991968903, 87333506688, 0⟩, ⟨1, 217, 3, 2457436, 2917807, 12792985260, 12547346274, 0⟩, ⟨2, 214, 3, 2917808, 3562438, 0, 0, 0⟩, ⟨3, 202, 2, 3562439, 4434613, 0, 0, 0⟩]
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
  | 0 => (baseRank_85_42, tailRank_85_42)
  | 1 => (baseRank_67_33, tailRank_67_33)
  | 2 => (baseRank_67_33, tailRank_67_33)
  | 3 => (baseRank_67_33, tailRank_67_33)
  | _ => (baseRank_85_42, tailRank_85_42)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 1)
  | 0, _ => rank_eq_85_42.symm
  | 1, _ => rank_eq_67_33.symm
  | 2, _ => rank_eq_67_33.symm
  | 3, _ => rank_eq_67_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (462594, 75682838, 25540108, 14759299016)
  | 1 => (229075, 29489985, 9957920, 4526410735)
  | 2 => (229075, 29489985, 9957920, 4526410735)
  | 3 => (229075, 29489985, 9957920, 4526410735)
  | _ => (462594, 75682838, 25540108, 14759299016)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 8) (b.u - 1)
  | 0, _ => groupStats_286_85_42.symm
  | 1, _ => groupStats_225_67_33.symm
  | 2, _ => groupStats_225_67_33.symm
  | 3, _ => groupStats_225_67_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 14 8 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 8 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 344470⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 209, 3, 1955907, 2602439, 52327927649, 51966904679, 0⟩, ⟨0, 221, 3, 2602440, 3043322, 0, 0, 0⟩, ⟨1, 217, 3, 3043323, 3704691, 0, 0, 0⟩, ⟨2, 203, 2, 3704692, 4434613, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 15 8 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 8 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 344551⟩
  | 2 => ⟨239, 75, 34, 3200000, 344484⟩
  | 3 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 212, 3, 2086978, 2731507, 40328112621, 39968578378, 0⟩, ⟨1, 209, 3, 2731508, 3192335, 0, 0, 0⟩, ⟨2, 219, 3, 3192336, 3854274, 0, 0, 0⟩, ⟨3, 205, 2, 3854275, 4434613, 7302755401, 7065495379, 0⟩]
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
  | 0 => (baseRank_67_33, tailRank_67_33)
  | 1 => (baseRank_67_33, tailRank_67_33)
  | 2 => (baseRank_67_33, tailRank_67_33)
  | 3 => (baseRank_67_33, tailRank_67_33)
  | _ => (baseRank_67_33, tailRank_67_33)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 1)
  | 0, _ => rank_eq_67_33.symm
  | 1, _ => rank_eq_67_33.symm
  | 2, _ => rank_eq_67_33.symm
  | 3, _ => rank_eq_67_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (226695, 28955675, 9852010, 4406457545)
  | 1 => (226695, 28955675, 9852010, 4406457545)
  | 2 => (226695, 28955675, 9852010, 4406457545)
  | 3 => (226695, 28955675, 9852010, 4406457545)
  | _ => (226695, 28955675, 9852010, 4406457545)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 8) (b.u - 1)
  | 0, _ => groupStats_223_67_33.symm
  | 1, _ => groupStats_223_67_33.symm
  | 2, _ => groupStats_223_67_33.symm
  | 3, _ => groupStats_223_67_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 16 8 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 16 8 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 344552⟩
  | 2 => ⟨239, 75, 34, 3200000, 344483⟩
  | 3 => ⟨239, 75, 34, 3200000, 344564⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 216, 3, 2218049, 2792410, 28783106975, 28425005035, 0⟩, ⟨1, 210, 3, 2792411, 3250509, 0, 0, 0⟩, ⟨2, 220, 3, 3250510, 3891137, 0, 0, 0⟩, ⟨3, 228, 3, 3891138, 4434613, 0, 0, 0⟩]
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
  | 0 => (baseRank_67_33, tailRank_67_33)
  | 1 => (baseRank_67_33, tailRank_67_33)
  | 2 => (baseRank_67_33, tailRank_67_33)
  | 3 => (baseRank_67_33, tailRank_67_33)
  | _ => (baseRank_67_33, tailRank_67_33)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 1)
  | 0, _ => rank_eq_67_33.symm
  | 1, _ => rank_eq_67_33.symm
  | 2, _ => rank_eq_67_33.symm
  | 3, _ => rank_eq_67_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (225505, 28690305, 9799055, 4347280035)
  | 1 => (225505, 28690305, 9799055, 4347280035)
  | 2 => (225505, 28690305, 9799055, 4347280035)
  | 3 => (225505, 28690305, 9799055, 4347280035)
  | _ => (225505, 28690305, 9799055, 4347280035)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 8) (b.u - 1)
  | 0, _ => groupStats_222_67_33.symm
  | 1, _ => groupStats_222_67_33.symm
  | 2, _ => groupStats_222_67_33.symm
  | 3, _ => groupStats_222_67_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 17 8 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 8 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 229776⟩
  | 2 => ⟨239, 75, 34, 3200000, 229770⟩
  | 3 => ⟨239, 75, 34, 3200000, 229925⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 220, 3, 2349120, 2942140, 13551106975, 13194894755, 0⟩, ⟨1, 214, 3, 2942141, 3459994, 0, 0, 0⟩, ⟨2, 223, 3, 3459995, 4111517, 0, 0, 0⟩, ⟨3, 226, 3, 4111518, 4434613, 0, 0, 0⟩]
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
  | 0 => (baseRank_67_33, tailRank_67_33)
  | 1 => (baseRank_67_33, tailRank_67_33)
  | 2 => (baseRank_67_33, tailRank_67_33)
  | 3 => (baseRank_67_33, tailRank_67_33)
  | _ => (baseRank_67_33, tailRank_67_33)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 1)
  | 0, _ => rank_eq_67_33.symm
  | 1, _ => rank_eq_67_33.symm
  | 2, _ => rank_eq_67_33.symm
  | 3, _ => rank_eq_67_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (224315, 28426125, 9746100, 4288632075)
  | 1 => (224315, 28426125, 9746100, 4288632075)
  | 2 => (224315, 28426125, 9746100, 4288632075)
  | 3 => (224315, 28426125, 9746100, 4288632075)
  | _ => (224315, 28426125, 9746100, 4288632075)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 8) (b.u - 1)
  | 0, _ => groupStats_221_67_33.symm
  | 1, _ => groupStats_221_67_33.symm
  | 2, _ => groupStats_221_67_33.symm
  | 3, _ => groupStats_221_67_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 18 8 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 18 8 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 20458⟩
  | 2 => ⟨239, 75, 34, 3200000, 13750⟩
  | 3 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 218, 3, 2480191, 3079685, 0, 0, 0⟩, ⟨1, 216, 3, 3079686, 3628793, 0, 0, 0⟩, ⟨2, 219, 3, 3628794, 4334304, 0, 0, 0⟩, ⟨3, 211, 2, 4334305, 4434613, 17807632500, 17659525695, 0⟩]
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
  | 0 => (baseRank_67_33, tailRank_67_33)
  | 1 => (baseRank_67_33, tailRank_67_33)
  | 2 => (baseRank_67_33, tailRank_67_33)
  | 3 => (baseRank_67_33, tailRank_67_33)
  | _ => (baseRank_67_33, tailRank_67_33)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 1)
  | 0, _ => rank_eq_67_33.symm
  | 1, _ => rank_eq_67_33.symm
  | 2, _ => rank_eq_67_33.symm
  | 3, _ => rank_eq_67_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (223125, 28163135, 9693145, 4230511285)
  | 1 => (223125, 28163135, 9693145, 4230511285)
  | 2 => (223125, 28163135, 9693145, 4230511285)
  | 3 => (223125, 28163135, 9693145, 4230511285)
  | _ => (223125, 28163135, 9693145, 4230511285)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 8) (b.u - 1)
  | 0, _ => groupStats_220_67_33.symm
  | 1, _ => groupStats_220_67_33.symm
  | 2, _ => groupStats_220_67_33.symm
  | 3, _ => groupStats_220_67_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 19 8 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 19 8 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 30469⟩
  | 1 => ⟨323, 109, 54, 4200000, 342993⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 30469⟩
private def bonds : List AQInterval := [⟨0, 291, 4, 2611262, 3092708, 123112396638, 122226024663, 0⟩, ⟨1, 288, 4, 3092709, 3624935, 0, 0, 0⟩, ⟨2, 212, 2, 3624936, 4295187, 81858806106, 81692274531, 0⟩, ⟨2, 227, 2, 4295188, 4434613, 67298780171, 67123758751, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_109_54, tailRank_109_54)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_109_54.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_323_109_54.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_101_53, tailRank_101_53)
  | 1 => (baseRank_101_53, tailRank_101_53)
  | 2 => (baseRank_67_33, tailRank_67_33)
  | _ => (baseRank_101_53, tailRank_101_53)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 1)
  | 0, _ => rank_eq_101_53.symm
  | 1, _ => rank_eq_101_53.symm
  | 2, _ => rank_eq_67_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (672282, 118239862, 43982978, 24544009828)
  | 1 => (672282, 118239862, 43982978, 24544009828)
  | 2 => (221935, 27901335, 9640190, 4172915285)
  | _ => (672282, 118239862, 43982978, 24544009828)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 8) (b.u - 1)
  | 0, _ => groupStats_303_101_53.symm
  | 1, _ => groupStats_303_101_53.symm
  | 2, _ => groupStats_219_67_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 20 8 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 8 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨323, 109, 54, 4200000, 45541⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 299, 4, 2742333, 3037387, 83266948712, 82365316454, 0⟩, ⟨1, 287, 4, 3037388, 3531042, 0, 0, 0⟩, ⟨2, 210, 2, 3531043, 4121750, 93279606106, 93111657638, 0⟩, ⟨2, 223, 2, 4121751, 4434613, 58306791610, 58137427043, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_109_54, tailRank_109_54)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_109_54.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_323_109_54.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_101_53, tailRank_101_53)
  | 1 => (baseRank_101_53, tailRank_101_53)
  | 2 => (baseRank_67_33, tailRank_67_33)
  | _ => (baseRank_101_53, tailRank_101_53)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 1)
  | 0, _ => rank_eq_101_53.symm
  | 1, _ => rank_eq_101_53.symm
  | 2, _ => rank_eq_67_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (669630, 117436306, 43804852, 24300532360)
  | 1 => (669630, 117436306, 43804852, 24300532360)
  | 2 => (220745, 27640725, 9587235, 4115841695)
  | _ => (669630, 117436306, 43804852, 24300532360)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 8) (b.u - 1)
  | 0, _ => groupStats_302_101_53.symm
  | 1, _ => groupStats_302_101_53.symm
  | 2, _ => groupStats_218_67_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 21 8 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 8 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨323, 109, 54, 4200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | 3 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 301, 4, 2873404, 2998447, 19678972615, 18792840428, 0⟩, ⟨1, 304, 4, 2998448, 3463957, 31497736809, 30596272482, 0⟩, ⟨2, 204, 2, 3463958, 4007769, 80978823681, 80819378556, 0⟩, ⟨3, 220, 2, 4007770, 4434613, 67516394494, 67347032309, 0⟩]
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
  | 0 => (baseRank_101_53, tailRank_101_53)
  | 1 => (baseRank_101_53, tailRank_101_53)
  | 2 => (baseRank_67_33, tailRank_67_33)
  | 3 => (baseRank_67_33, tailRank_67_33)
  | _ => (baseRank_101_53, tailRank_101_53)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 1)
  | 0, _ => rank_eq_101_53.symm
  | 1, _ => rank_eq_101_53.symm
  | 2, _ => rank_eq_67_33.symm
  | 3, _ => rank_eq_67_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (666978, 116635402, 43626726, 24058659352)
  | 1 => (666978, 116635402, 43626726, 24058659352)
  | 2 => (219555, 27381305, 9534280, 4059288135)
  | 3 => (219555, 27381305, 9534280, 4059288135)
  | _ => (666978, 116635402, 43626726, 24058659352)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 8) (b.u - 1)
  | 0, _ => groupStats_301_101_53.symm
  | 1, _ => groupStats_301_101_53.symm
  | 2, _ => groupStats_217_67_33.symm
  | 3, _ => groupStats_217_67_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 22 8 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 8 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 306, 4, 3004475, 3514384, 0, 0, 0⟩, ⟨1, 206, 2, 3514385, 4039017, 85036417809, 84874138104, 0⟩, ⟨1, 221, 2, 4039018, 4434613, 69631591610, 69460822060, 0⟩]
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
  | 0 => (baseRank_101_53, tailRank_101_53)
  | 1 => (baseRank_67_33, tailRank_67_33)
  | _ => (baseRank_101_53, tailRank_101_53)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 1)
  | 0, _ => rank_eq_101_53.symm
  | 1, _ => rank_eq_67_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (664326, 115837150, 43448600, 23818385500)
  | 1 => (218365, 27123075, 9481325, 4003252225)
  | _ => (664326, 115837150, 43448600, 23818385500)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 8) (b.u - 1)
  | 0, _ => groupStats_300_101_53.symm
  | 1, _ => groupStats_216_67_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 23 8 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 8 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 13774⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 13774⟩
private def bonds : List AQInterval := [⟨0, 309, 4, 3135546, 3713472, 0, 0, 0⟩, ⟨1, 213, 2, 3713473, 4315659, 83897203193, 83729262268, 0⟩, ⟨1, 224, 2, 4315660, 4434613, 44668394494, 44501866889, 0⟩]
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
  | 0 => (baseRank_101_53, tailRank_101_53)
  | 1 => (baseRank_67_33, tailRank_67_33)
  | _ => (baseRank_101_53, tailRank_101_53)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 1)
  | 0, _ => rank_eq_101_53.symm
  | 1, _ => rank_eq_67_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (661674, 115041550, 43270474, 23579705500)
  | 1 => (217175, 26866035, 9428370, 3947731585)
  | _ => (661674, 115041550, 43270474, 23579705500)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 8) (b.u - 1)
  | 0, _ => groupStats_299_101_53.symm
  | 1, _ => groupStats_215_67_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 24 8 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 8 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 268, 3, 3266617, 3872763, 25314974801, 24902945572, 0⟩, ⟨1, 214, 2, 3872764, 4434613, 70402806106, 70237695791, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_88_43, tailRank_88_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_88_43, tailRank_88_43)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_88_43.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_284_88_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_80_42, tailRank_80_42)
  | 1 => (baseRank_67_33, tailRank_67_33)
  | _ => (baseRank_80_42, tailRank_80_42)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 1)
  | 0, _ => rank_eq_80_42.symm
  | 1, _ => rank_eq_67_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (369820, 55052750, 19192920, 9738554110)
  | 1 => (215985, 26610185, 9375415, 3892723835)
  | _ => (369820, 55052750, 19192920, 9738554110)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 8) (b.u - 1)
  | 0, _ => groupStats_259_80_42.symm
  | 1, _ => groupStats_214_67_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 25 8 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 8 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p25

namespace p26
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 271, 3, 3397688, 4006705, 18406536648, 17821931916, 0⟩, ⟨1, 217, 2, 4006706, 4434613, 61049203193, 60884096848, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_88_43, tailRank_88_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_88_43, tailRank_88_43)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_88_43.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_284_88_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_80_42, tailRank_80_42)
  | 1 => (baseRank_67_33, tailRank_67_33)
  | _ => (baseRank_80_42, tailRank_80_42)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 1)
  | 0, _ => rank_eq_80_42.symm
  | 1, _ => rank_eq_67_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (368139, 54617371, 19103540, 9625790949)
  | 1 => (214795, 26355525, 9322460, 3838226595)
  | _ => (368139, 54617371, 19103540, 9625790949)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 26) (b.w - 8) (b.u - 1)
  | 0, _ => groupStats_258_80_42.symm
  | 1, _ => groupStats_213_67_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 26 8 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 26 8 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p26

namespace p27
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 274, 3, 3528759, 4081780, 4958536648, 4376601344, 0⟩, ⟨1, 218, 2, 4081781, 4434613, 63055600286, 62889090943, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_88_43, tailRank_88_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_88_43, tailRank_88_43)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_88_43.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_284_88_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_80_42, tailRank_80_42)
  | 1 => (baseRank_67_33, tailRank_67_33)
  | _ => (baseRank_80_42, tailRank_80_42)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 1)
  | 0, _ => rank_eq_80_42.symm
  | 1, _ => rank_eq_67_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (366458, 54183673, 19014160, 9513896865)
  | 1 => (213605, 26102055, 9269505, 3784237485)
  | _ => (366458, 54183673, 19014160, 9513896865)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 27) (b.w - 8) (b.u - 1)
  | 0, _ => groupStats_257_80_42.symm
  | 1, _ => groupStats_212_67_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 27 8 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 27 8 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p27

namespace p28
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 287, 3, 3659830, 4164495, 129038633195, 128480002585, 0⟩, ⟨1, 220, 2, 4164496, 4434613, 51631600286, 51466508233, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_100_47, tailRank_100_47)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_100_47, tailRank_100_47)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_100_47.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_305_100_47.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_92_46, tailRank_92_46)
  | 1 => (baseRank_67_33, tailRank_67_33)
  | _ => (baseRank_92_46, tailRank_92_46)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 1)
  | 0, _ => rank_eq_92_46.symm
  | 1, _ => rank_eq_67_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (512488, 82360356, 30536088, 15628489444)
  | 1 => (212415, 25849775, 9216550, 3730754125)
  | _ => (512488, 82360356, 30536088, 15628489444)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 28) (b.w - 8) (b.u - 1)
  | 0, _ => groupStats_277_92_46.symm
  | 1, _ => groupStats_211_67_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 28 8 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 28 8 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p28

namespace p29
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 292, 3, 3790901, 4434613, 107077018172, 106515148042, 0⟩]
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
  | 0 => (baseRank_92_46, tailRank_92_46)
  | _ => (baseRank_92_46, tailRank_92_46)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 1)
  | 0, _ => rank_eq_92_46.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (510279, 81748463, 30400963, 15458995083)
  | _ => (510279, 81748463, 30400963, 15458995083)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 29) (b.w - 8) (b.u - 1)
  | 0, _ => groupStats_276_92_46.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 1481 2030 4434613 (323, 109, 54, 4200000) 29 8 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 29 8 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p29

namespace p30
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 296, 3, 3921972, 4434613, 210933320134, 209924780217, 0⟩]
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
  | 0 => (645762, 110323642, 42201718, 22180799368)
  | _ => (645762, 110323642, 42201718, 22180799368)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 30) (b.w - 8) (b.u - 1)
  | 0, _ => groupStats_293_101_53.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 1481 2030 4434613 (323, 109, 54, 4200000) 30 8 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 30 8 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p30

namespace p31
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 299, 3, 4053043, 4434613, 193454561040, 192785607703, 0⟩]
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
  | 0 => (643110, 109546606, 42023592, 21953127820)
  | _ => (643110, 109546606, 42023592, 21953127820)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 31) (b.w - 8) (b.u - 1)
  | 0, _ => groupStats_292_101_53.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 1481 2030 4434613 (323, 109, 54, 4200000) 31 8 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 31 8 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 302, 3, 4184114, 4434613, 148900961040, 148236219079, 0⟩]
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
  | 0 => (640458, 108772222, 41845466, 21727007692)
  | _ => (640458, 108772222, 41845466, 21727007692)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 32) (b.w - 8) (b.u - 1)
  | 0, _ => groupStats_291_101_53.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 1481 2030 4434613 (323, 109, 54, 4200000) 32 8 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 32 8 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p32

namespace p33
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 305, 3, 4315185, 4434613, 104347361040, 103686830455, 0⟩]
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
  | 0 => (637806, 108000490, 41667340, 21502433680)
  | _ => (637806, 108000490, 41667340, 21502433680)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 33) (b.w - 8) (b.u - 1)
  | 0, _ => groupStats_290_101_53.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 1481 2030 4434613 (323, 109, 54, 4200000) 33 8 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 33 8 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p33

theorem choose (d : Nat) (hd : 8 - 1 ≤ d) (hdHi : d ≤ 33)
    (hLive : lamStartExact d 8 1481 2030 ≤ 4434613) : HasBook d 8 1 := by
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
  | 26 => exact p26.offer
  | 27 => exact p27.offer
  | 28 => exact p28.offer
  | 29 => exact p29.offer
  | 30 => exact p30.offer
  | 31 => exact p31.offer
  | 32 => exact p32.offer
  | 33 => exact p33.offer
  | _ + 34 => omega

end R8H1

end Koala7000.Anchor25QCert.UpperLow7040

end BundlePiece3

section BundlePiece4

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.UpperLow7040

namespace R8H2

namespace p6
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 229782⟩
  | 2 => ⟨239, 75, 34, 3200000, 229883⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 202, 4, 776268, 1504955, 651388155, 178599294, 0⟩, ⟨1, 198, 4, 1504956, 1914226, 0, 0, 0⟩, ⟨2, 202, 4, 1914227, 2459497, 0, 0, 0⟩, ⟨0, 202, 2, 2459498, 4434613, 130039274641, 129786787619, 0⟩]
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
  | 0 => (238194, 31621392, 10354894, 5019418206)
  | 1 => (238194, 31621392, 10354894, 5019418206)
  | 2 => (238194, 31621392, 10354894, 5019418206)
  | _ => (238194, 31621392, 10354894, 5019418206)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 6) (b.w - 8) (b.u - 2)
  | 0, _ => groupStats_233_67_32.symm
  | 1, _ => groupStats_233_67_32.symm
  | 2, _ => groupStats_233_67_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 6 8 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 6 8 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p6

namespace p7
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 20431⟩
  | 1 => ⟨239, 75, 34, 3200000, 344514⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 20431⟩
private def bonds : List AQInterval := [⟨0, 200, 4, 907339, 1521713, 0, 0, 0⟩, ⟨1, 190, 3, 1521714, 2026459, 71109837726, 70877792814, 0⟩, ⟨2, 212, 3, 2026460, 2561043, 41493780955, 41242872191, 0⟩, ⟨2, 185, 1, 2561044, 4434613, 307295803782, 307179781326, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 7 8 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 7 8 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p7

namespace p8
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 229765⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 239, 4, 1038410, 1596919, 81696048864, 80905230819, 0⟩, ⟨1, 192, 3, 1596920, 2105696, 73327428915, 73091610915, 0⟩, ⟨2, 214, 3, 2105697, 2624606, 44392972391, 44138304037, 0⟩, ⟨3, 192, 2, 2624607, 3871004, 36347885627, 36107022194, 0⟩, ⟨3, 215, 2, 3871005, 4434613, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 8 8 2 bonds = true :=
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
private def bonds : List AQInterval := [⟨0, 244, 4, 1169481, 1813679, 64886048864, 64098567604, 0⟩, ⟨1, 207, 3, 1813680, 2292742, 53864989579, 53615969741, 0⟩, ⟨1, 213, 3, 2292743, 2809165, 23480989579, 23235739256, 0⟩, ⟨2, 195, 2, 2809166, 4115527, 27022685958, 26782979432, 0⟩, ⟨2, 243, 2, 4115528, 4434613, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 9 8 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 9 8 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 6358⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 344546⟩
  | 3 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨323, 109, 54, 4200000, 6358⟩
private def bonds : List AQInterval := [⟨0, 281, 5, 1300552, 1985239, 178546249700, 176881703336, 0⟩, ⟨1, 203, 3, 1985240, 2483100, 29977020120, 29743088664, 0⟩, ⟨2, 205, 3, 2483101, 3002411, 0, 0, 0⟩, ⟨3, 197, 2, 3002412, 4386515, 0, 0, 0⟩, ⟨3, 245, 2, 4386516, 4434613, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 10 8 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 8 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 20447⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 344527⟩
  | _ => ⟨323, 109, 54, 4200000, 20447⟩
private def bonds : List AQInterval := [⟨0, 278, 5, 1431623, 2130656, 111715849700, 110057620400, 0⟩, ⟨1, 207, 3, 2130657, 2622450, 34767402610, 34525925375, 0⟩, ⟨2, 208, 3, 2622451, 3207422, 0, 0, 0⟩, ⟨1, 215, 2, 3207423, 4434613, 133455580171, 133272351173, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 11 8 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 8 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 45470⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 344509⟩
  | 3 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨323, 109, 54, 4200000, 45470⟩
private def bonds : List AQInterval := [⟨0, 281, 5, 1562694, 2252529, 44885449700, 43233537464, 0⟩, ⟨1, 210, 3, 2252530, 2704573, 19561002610, 19321411919, 0⟩, ⟨2, 210, 3, 2704574, 3317267, 0, 0, 0⟩, ⟨3, 201, 2, 3317268, 4434613, 12313813940, 12075932233, 0⟩]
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
  | 0 => (693498, 124763782, 45407986, 26550226612)
  | 1 => (231066, 29978388, 10037962, 4640684994)
  | 2 => (231066, 29978388, 10037962, 4640684994)
  | 3 => (231066, 29978388, 10037962, 4640684994)
  | _ => (693498, 124763782, 45407986, 26550226612)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 8) (b.u - 2)
  | 0, _ => groupStats_311_101_52.symm
  | 1, _ => groupStats_227_67_32.symm
  | 2, _ => groupStats_227_67_32.symm
  | 3, _ => groupStats_227_67_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 12 8 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 8 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 9321⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 344499⟩
  | 3 => ⟨239, 75, 34, 3200000, 344379⟩
  | _ => ⟨323, 109, 54, 4200000, 9321⟩
private def bonds : List AQInterval := [⟨0, 293, 5, 1693765, 2303657, 0, 0, 0⟩, ⟨1, 213, 3, 2303658, 2745221, 23362589579, 23117353945, 0⟩, ⟨2, 211, 3, 2745222, 3337470, 0, 0, 0⟩, ⟨3, 225, 3, 3337471, 4116345, 0, 0, 0⟩, ⟨1, 214, 2, 4116346, 4434613, 0, 0, 0⟩]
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
  | 0 => (690846, 123939010, 45229860, 26293722520)
  | 1 => (229878, 29708712, 9985140, 4579468542)
  | 2 => (229878, 29708712, 9985140, 4579468542)
  | 3 => (229878, 29708712, 9985140, 4579468542)
  | _ => (690846, 123939010, 45229860, 26293722520)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 8) (b.u - 2)
  | 0, _ => groupStats_310_101_52.symm
  | 1, _ => groupStats_226_67_32.symm
  | 2, _ => groupStats_226_67_32.symm
  | 3, _ => groupStats_226_67_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 13 8 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 8 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 344496⟩
  | 3 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 271, 4, 1824836, 2465796, 83623315608, 82706037183, 0⟩, ⟨1, 217, 3, 2465797, 2917042, 9464985260, 9219759154, 0⟩, ⟨2, 214, 3, 2917043, 3561588, 0, 0, 0⟩, ⟨3, 201, 2, 3561589, 4434613, 0, 0, 0⟩]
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
  | 0 => (baseRank_85_41, tailRank_85_41)
  | 1 => (baseRank_67_32, tailRank_67_32)
  | 2 => (baseRank_67_32, tailRank_67_32)
  | 3 => (baseRank_67_32, tailRank_67_32)
  | _ => (baseRank_85_41, tailRank_85_41)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 2)
  | 0, _ => rank_eq_85_41.symm
  | 1, _ => rank_eq_67_32.symm
  | 2, _ => rank_eq_67_32.symm
  | 3, _ => rank_eq_67_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (462105, 75602520, 25498788, 14743670760)
  | 1 => (228690, 29440224, 9932318, 4518790254)
  | 2 => (228690, 29440224, 9932318, 4518790254)
  | 3 => (228690, 29440224, 9932318, 4518790254)
  | _ => (462105, 75602520, 25498788, 14743670760)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 8) (b.u - 2)
  | 0, _ => groupStats_286_85_41.symm
  | 1, _ => groupStats_225_67_32.symm
  | 2, _ => groupStats_225_67_32.symm
  | 3, _ => groupStats_225_67_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 14 8 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 8 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 344471⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 209, 3, 1955907, 2609866, 46824810252, 46464470013, 0⟩, ⟨0, 221, 3, 2609867, 3045204, 0, 0, 0⟩, ⟨1, 217, 3, 3045205, 3709533, 0, 0, 0⟩, ⟨2, 203, 2, 3709534, 4434613, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 15 8 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 8 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 344548⟩
  | 2 => ⟨239, 75, 34, 3200000, 344477⟩
  | 3 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 213, 3, 2086978, 2725360, 38296810045, 37937527811, 0⟩, ⟨1, 209, 3, 2725361, 3178324, 0, 0, 0⟩, ⟨2, 219, 3, 3178325, 3853013, 0, 0, 0⟩, ⟨3, 205, 2, 3853014, 4434613, 4242814246, 4005933848, 0⟩]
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
  | 0 => (226314, 28906812, 9826674, 4399038666)
  | 1 => (226314, 28906812, 9826674, 4399038666)
  | 2 => (226314, 28906812, 9826674, 4399038666)
  | 3 => (226314, 28906812, 9826674, 4399038666)
  | _ => (226314, 28906812, 9826674, 4399038666)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 8) (b.u - 2)
  | 0, _ => groupStats_223_67_32.symm
  | 1, _ => groupStats_223_67_32.symm
  | 2, _ => groupStats_223_67_32.symm
  | 3, _ => groupStats_223_67_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 16 8 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 16 8 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 229802⟩
  | 2 => ⟨239, 75, 34, 3200000, 344479⟩
  | 3 => ⟨239, 75, 34, 3200000, 229813⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 216, 3, 2218049, 2781765, 23931906975, 23574406887, 0⟩, ⟨1, 210, 3, 2781766, 3241390, 0, 0, 0⟩, ⟨2, 220, 3, 3241391, 3891137, 0, 0, 0⟩, ⟨3, 228, 3, 3891138, 4434613, 0, 0, 0⟩]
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
  | 0 => (225126, 28641888, 9773852, 4339960614)
  | 1 => (225126, 28641888, 9773852, 4339960614)
  | 2 => (225126, 28641888, 9773852, 4339960614)
  | 3 => (225126, 28641888, 9773852, 4339960614)
  | _ => (225126, 28641888, 9773852, 4339960614)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 8) (b.u - 2)
  | 0, _ => groupStats_222_67_32.symm
  | 1, _ => groupStats_222_67_32.symm
  | 2, _ => groupStats_222_67_32.symm
  | 3, _ => groupStats_222_67_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 17 8 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 8 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 153289⟩
  | 2 => ⟨239, 75, 34, 3200000, 153286⟩
  | 3 => ⟨239, 75, 34, 3200000, 68341⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 220, 3, 2349120, 2945434, 8725506975, 8369893431, 0⟩, ⟨1, 214, 3, 2945435, 3471527, 0, 0, 0⟩, ⟨2, 223, 3, 3471528, 4128870, 0, 0, 0⟩, ⟨3, 227, 3, 4128871, 4434613, 0, 0, 0⟩]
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
  | 0 => (223938, 28378152, 9721030, 4281411222)
  | 1 => (223938, 28378152, 9721030, 4281411222)
  | 2 => (223938, 28378152, 9721030, 4281411222)
  | 3 => (223938, 28378152, 9721030, 4281411222)
  | _ => (223938, 28378152, 9721030, 4281411222)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 8) (b.u - 2)
  | 0, _ => groupStats_221_67_32.symm
  | 1, _ => groupStats_221_67_32.symm
  | 2, _ => groupStats_221_67_32.symm
  | 3, _ => groupStats_221_67_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 18 8 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 18 8 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 13749⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 219, 3, 2480191, 3072880, 0, 0, 0⟩, ⟨1, 193, 2, 3072881, 3624746, 87647644260, 87495541650, 0⟩, ⟨0, 213, 2, 3624747, 4326649, 81686003193, 81518336595, 0⟩, ⟨2, 211, 2, 4326650, 4434613, 15801232500, 15653374614, 0⟩]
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
  | 0 => (222750, 28115604, 9668208, 4223388114)
  | 1 => (222750, 28115604, 9668208, 4223388114)
  | 2 => (222750, 28115604, 9668208, 4223388114)
  | _ => (222750, 28115604, 9668208, 4223388114)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 8) (b.u - 2)
  | 0, _ => groupStats_220_67_32.symm
  | 1, _ => groupStats_220_67_32.symm
  | 2, _ => groupStats_220_67_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 19 8 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 19 8 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 30469⟩
  | 1 => ⟨323, 109, 54, 4200000, 343010⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 30469⟩
private def bonds : List AQInterval := [⟨0, 291, 4, 2611262, 3074080, 123112396638, 122226024663, 0⟩, ⟨1, 287, 4, 3074081, 3604225, 0, 0, 0⟩, ⟨2, 212, 2, 3604226, 4274910, 79602806106, 79436554416, 0⟩, ⟨2, 226, 2, 4274911, 4434613, 62671583015, 62498264725, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_109_54, tailRank_109_54)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_109_54.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_323_109_54.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_101_52, tailRank_101_52)
  | 1 => (baseRank_101_52, tailRank_101_52)
  | 2 => (baseRank_67_32, tailRank_67_32)
  | _ => (baseRank_101_52, tailRank_101_52)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 2)
  | 0, _ => rank_eq_101_52.symm
  | 1, _ => rank_eq_101_52.symm
  | 2, _ => rank_eq_67_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (672282, 118239862, 43982978, 24544009828)
  | 1 => (672282, 118239862, 43982978, 24544009828)
  | 2 => (221562, 27854244, 9615386, 4165888914)
  | _ => (672282, 118239862, 43982978, 24544009828)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 8) (b.u - 2)
  | 0, _ => groupStats_303_101_52.symm
  | 1, _ => groupStats_303_101_52.symm
  | 2, _ => groupStats_219_67_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 20 8 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 8 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨323, 109, 54, 4200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 299, 4, 2742333, 3012866, 83266948712, 82365316454, 0⟩, ⟨1, 304, 4, 3012867, 3489269, 33274336809, 32372704551, 0⟩, ⟨2, 209, 2, 3489270, 4068747, 88943609025, 88777357335, 0⟩, ⟨2, 222, 2, 4068748, 4434613, 69570788735, 69398885353, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_109_54, tailRank_109_54)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_109_54.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_323_109_54.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_101_52, tailRank_101_52)
  | 1 => (baseRank_101_52, tailRank_101_52)
  | 2 => (baseRank_67_32, tailRank_67_32)
  | _ => (baseRank_101_52, tailRank_101_52)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 2)
  | 0, _ => rank_eq_101_52.symm
  | 1, _ => rank_eq_101_52.symm
  | 2, _ => rank_eq_67_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (669630, 117436306, 43804852, 24300532360)
  | 1 => (669630, 117436306, 43804852, 24300532360)
  | 2 => (220374, 27594072, 9562564, 4108911246)
  | _ => (669630, 117436306, 43804852, 24300532360)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 8) (b.u - 2)
  | 0, _ => groupStats_302_101_52.symm
  | 1, _ => groupStats_302_101_52.symm
  | 2, _ => groupStats_218_67_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 21 8 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 8 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨323, 109, 54, 4200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | 3 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 301, 4, 2873404, 2983922, 19678972615, 18792840428, 0⟩, ⟨1, 304, 4, 2983923, 3422036, 31497736809, 30596272482, 0⟩, ⟨2, 203, 2, 3422037, 3963621, 76818826620, 76661064378, 0⟩, ⟨3, 219, 2, 3963622, 4434613, 63090797386, 62923132376, 0⟩]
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
  | 0 => (baseRank_101_52, tailRank_101_52)
  | 1 => (baseRank_101_52, tailRank_101_52)
  | 2 => (baseRank_67_32, tailRank_67_32)
  | 3 => (baseRank_67_32, tailRank_67_32)
  | _ => (baseRank_101_52, tailRank_101_52)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 2)
  | 0, _ => rank_eq_101_52.symm
  | 1, _ => rank_eq_101_52.symm
  | 2, _ => rank_eq_67_32.symm
  | 3, _ => rank_eq_67_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (666978, 116635402, 43626726, 24058659352)
  | 1 => (666978, 116635402, 43626726, 24058659352)
  | 2 => (219186, 27335088, 9509742, 4052452734)
  | 3 => (219186, 27335088, 9509742, 4052452734)
  | _ => (666978, 116635402, 43626726, 24058659352)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 8) (b.u - 2)
  | 0, _ => groupStats_301_101_52.symm
  | 1, _ => groupStats_301_101_52.symm
  | 2, _ => groupStats_217_67_32.symm
  | 3, _ => groupStats_217_67_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 22 8 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 8 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 306, 4, 3004475, 3514384, 0, 0, 0⟩, ⟨1, 206, 2, 3514385, 4042280, 82838017809, 82676010843, 0⟩, ⟨1, 221, 2, 4042281, 4434613, 67317991610, 67147509091, 0⟩]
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
  | 0 => (baseRank_101_52, tailRank_101_52)
  | 1 => (baseRank_67_32, tailRank_67_32)
  | _ => (baseRank_101_52, tailRank_101_52)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 2)
  | 0, _ => rank_eq_101_52.symm
  | 1, _ => rank_eq_67_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (664326, 115837150, 43448600, 23818385500)
  | 1 => (217998, 27077292, 9456920, 3996511002)
  | _ => (664326, 115837150, 43448600, 23818385500)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 8) (b.u - 2)
  | 0, _ => groupStats_300_101_52.symm
  | 1, _ => groupStats_216_67_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 23 8 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 8 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 13774⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 13774⟩
private def bonds : List AQInterval := [⟨0, 309, 4, 3135546, 3713472, 0, 0, 0⟩, ⟨1, 211, 2, 3713473, 4323495, 77526009025, 77361173831, 0⟩, ⟨1, 224, 2, 4323496, 4434613, 42412394494, 42246146774, 0⟩]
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
  | 0 => (baseRank_101_52, tailRank_101_52)
  | 1 => (baseRank_67_32, tailRank_67_32)
  | _ => (baseRank_101_52, tailRank_101_52)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 2)
  | 0, _ => rank_eq_101_52.symm
  | 1, _ => rank_eq_67_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (661674, 115041550, 43270474, 23579705500)
  | 1 => (216810, 26820684, 9404098, 3941083674)
  | _ => (661674, 115041550, 43270474, 23579705500)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 8) (b.u - 2)
  | 0, _ => groupStats_299_101_52.symm
  | 1, _ => groupStats_215_67_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 24 8 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 8 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 268, 3, 3266617, 3872763, 25314974801, 24902945572, 0⟩, ⟨1, 214, 2, 3872764, 4434613, 68166006106, 68001173294, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_88_43, tailRank_88_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_88_43, tailRank_88_43)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_88_43.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_284_88_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_80_41, tailRank_80_41)
  | 1 => (baseRank_67_32, tailRank_67_32)
  | _ => (baseRank_80_41, tailRank_80_41)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 2)
  | 0, _ => rank_eq_80_41.symm
  | 1, _ => rank_eq_67_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (369820, 55052750, 19192920, 9738554110)
  | 1 => (215622, 26565264, 9351276, 3886168374)
  | _ => (369820, 55052750, 19192920, 9738554110)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 8) (b.u - 2)
  | 0, _ => groupStats_259_80_41.symm
  | 1, _ => groupStats_214_67_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 25 8 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 8 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p25

namespace p26
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 271, 3, 3397688, 4006705, 18406536648, 17821931916, 0⟩, ⟨1, 217, 2, 4006706, 4434613, 58812403193, 58647574351, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_88_43, tailRank_88_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_88_43, tailRank_88_43)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_88_43.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_284_88_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_80_41, tailRank_80_41)
  | 1 => (baseRank_67_32, tailRank_67_32)
  | _ => (baseRank_80_41, tailRank_80_41)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 2)
  | 0, _ => rank_eq_80_41.symm
  | 1, _ => rank_eq_67_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (368139, 54617371, 19103540, 9625790949)
  | 1 => (214434, 26311032, 9298454, 3831762726)
  | _ => (368139, 54617371, 19103540, 9625790949)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 26) (b.w - 8) (b.u - 2)
  | 0, _ => groupStats_258_80_41.symm
  | 1, _ => groupStats_213_67_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 26 8 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 26 8 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p26

namespace p27
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 274, 3, 3528759, 4081780, 4958536648, 4376601344, 0⟩, ⟨1, 218, 2, 4081781, 4434613, 60799600286, 60633370828, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_88_43, tailRank_88_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_88_43, tailRank_88_43)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_88_43.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_284_88_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_80_41, tailRank_80_41)
  | 1 => (baseRank_67_32, tailRank_67_32)
  | _ => (baseRank_80_41, tailRank_80_41)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 2)
  | 0, _ => rank_eq_80_41.symm
  | 1, _ => rank_eq_67_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (366458, 54183673, 19014160, 9513896865)
  | 1 => (213246, 26057988, 9245632, 3777864354)
  | _ => (366458, 54183673, 19014160, 9513896865)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 27) (b.w - 8) (b.u - 2)
  | 0, _ => groupStats_257_80_41.symm
  | 1, _ => groupStats_212_67_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 27 8 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 27 8 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p27

namespace p28
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 288, 3, 3659830, 4183396, 130152225672, 129590470275, 0⟩, ⟨1, 221, 2, 4183397, 4434613, 51429997386, 51263779044, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_100_47, tailRank_100_47)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_100_47, tailRank_100_47)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_100_47.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_305_100_47.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_92_45, tailRank_92_45)
  | 1 => (baseRank_67_32, tailRank_67_32)
  | _ => (baseRank_92_45, tailRank_92_45)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 2)
  | 0, _ => rank_eq_92_45.symm
  | 1, _ => rank_eq_67_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (512256, 82322888, 30514744, 15621397784)
  | 1 => (212058, 25806132, 9192810, 3724470882)
  | _ => (512256, 82322888, 30514744, 15621397784)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 28) (b.w - 8) (b.u - 2)
  | 0, _ => groupStats_277_92_45.symm
  | 1, _ => groupStats_211_67_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 28 8 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 28 8 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p28

namespace p29
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 292, 3, 3790901, 4434613, 105022618172, 104461002916, 0⟩]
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
  | 0 => (baseRank_92_45, tailRank_92_45)
  | _ => (baseRank_92_45, tailRank_92_45)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 2)
  | 0, _ => rank_eq_92_45.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (510048, 81711272, 30379711, 15451980152)
  | _ => (510048, 81711272, 30379711, 15451980152)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 29) (b.w - 8) (b.u - 2)
  | 0, _ => groupStats_276_92_45.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 1481 2030 4434613 (323, 109, 54, 4200000) 29 8 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 29 8 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p29

namespace p30
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 296, 3, 3921972, 4434613, 210933320134, 209924780217, 0⟩]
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
  | 0 => (645762, 110323642, 42201718, 22180799368)
  | _ => (645762, 110323642, 42201718, 22180799368)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 30) (b.w - 8) (b.u - 2)
  | 0, _ => groupStats_293_101_52.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 1481 2030 4434613 (323, 109, 54, 4200000) 30 8 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 30 8 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p30

namespace p31
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 299, 3, 4053043, 4434613, 193454561040, 192785607703, 0⟩]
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
  | 0 => (643110, 109546606, 42023592, 21953127820)
  | _ => (643110, 109546606, 42023592, 21953127820)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 31) (b.w - 8) (b.u - 2)
  | 0, _ => groupStats_292_101_52.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 1481 2030 4434613 (323, 109, 54, 4200000) 31 8 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 31 8 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 302, 3, 4184114, 4434613, 148900961040, 148236219079, 0⟩]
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
  | 0 => (640458, 108772222, 41845466, 21727007692)
  | _ => (640458, 108772222, 41845466, 21727007692)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 32) (b.w - 8) (b.u - 2)
  | 0, _ => groupStats_291_101_52.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 1481 2030 4434613 (323, 109, 54, 4200000) 32 8 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 32 8 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p32

namespace p33
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 306, 3, 4315185, 4434613, 109769551990, 109104916028, 0⟩]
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
  | 0 => (637806, 108000490, 41667340, 21502433680)
  | _ => (637806, 108000490, 41667340, 21502433680)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 33) (b.w - 8) (b.u - 2)
  | 0, _ => groupStats_290_101_52.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 1481 2030 4434613 (323, 109, 54, 4200000) 33 8 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 33 8 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p33

theorem choose (d : Nat) (hd : 8 - 2 ≤ d) (hdHi : d ≤ 33)
    (hLive : lamStartExact d 8 1481 2030 ≤ 4434613) : HasBook d 8 2 := by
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
  | 26 => exact p26.offer
  | 27 => exact p27.offer
  | 28 => exact p28.offer
  | 29 => exact p29.offer
  | 30 => exact p30.offer
  | 31 => exact p31.offer
  | 32 => exact p32.offer
  | 33 => exact p33.offer
  | _ + 34 => omega

end R8H2

end Koala7000.Anchor25QCert.UpperLow7040

end BundlePiece4

section BundlePiece5

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.UpperLow7040

namespace R8H3

namespace p5
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 344507⟩
  | 2 => ⟨239, 75, 34, 3200000, 344687⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 198, 4, 645197, 1399767, 3520708308, 3047563472, 0⟩, ⟨1, 196, 4, 1399768, 1808134, 0, 0, 0⟩, ⟨2, 199, 4, 1808135, 2358741, 0, 0, 0⟩, ⟨0, 201, 2, 2358742, 4434613, 0, 0, 0⟩]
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
  | 0 => (238576, 31791584, 10354928, 5067322864)
  | 1 => (238576, 31791584, 10354928, 5067322864)
  | 2 => (238576, 31791584, 10354928, 5067322864)
  | _ => (238576, 31791584, 10354928, 5067322864)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 5) (b.w - 8) (b.u - 3)
  | 0, _ => groupStats_234_67_31.symm
  | 1, _ => groupStats_234_67_31.symm
  | 2, _ => groupStats_234_67_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 5 8 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 5 8 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p5

namespace p6
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 68226⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 68226⟩
private def bonds : List AQInterval := [⟨0, 195, 4, 776268, 1475166, 0, 0, 0⟩, ⟨1, 198, 3, 1475167, 1894261, 73682602610, 73436297458, 0⟩, ⟨1, 209, 3, 1894262, 2440362, 49839380955, 49587436815, 0⟩, ⟨1, 202, 2, 2440363, 4434613, 125591947665, 125340012390, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 6 8 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 6 8 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p6

namespace p7
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 153301⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 259, 5, 907339, 1448724, 0, 0, 0⟩, ⟨1, 188, 3, 1448725, 1955245, 62722646545, 62495143313, 0⟩, ⟨2, 211, 3, 1955246, 2488545, 52636172391, 52380481365, 0⟩, ⟨3, 191, 2, 2488546, 3918696, 25903943236, 25664375504, 0⟩, ⟨3, 240, 2, 3918697, 4434613, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 7 8 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 7 8 3 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p7

namespace p8
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 344496⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 266, 5, 1038410, 1605865, 51836682240, 50513100120, 0⟩, ⟨1, 192, 3, 1605866, 2113248, 66927428915, 66692404915, 0⟩, ⟨2, 214, 3, 2113249, 2609985, 37480972391, 37227161557, 0⟩, ⟨3, 191, 2, 2609986, 3742371, 32860913240, 32620482409, 0⟩, ⟨3, 215, 2, 3742372, 4434613, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 8 8 3 bonds = true :=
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
private def bonds : List AQInterval := [⟨0, 244, 4, 1169481, 1813679, 64886048864, 64098567604, 0⟩, ⟨1, 207, 3, 1813680, 2304073, 47106589579, 46858408205, 0⟩, ⟨1, 214, 3, 2304074, 2818569, 18149785260, 17903481696, 0⟩, ⟨2, 195, 2, 2818570, 4160799, 13456305534, 13218282088, 0⟩, ⟨2, 243, 2, 4160800, 4434613, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 9 8 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 9 8 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 6358⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 344545⟩
  | 3 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨323, 109, 54, 4200000, 6358⟩
private def bonds : List AQInterval := [⟨0, 281, 5, 1300552, 1985239, 178546249700, 176881703336, 0⟩, ⟨1, 211, 3, 1985240, 2480833, 33250585260, 33002408253, 0⟩, ⟨2, 205, 3, 2480834, 2999107, 0, 0, 0⟩, ⟨3, 197, 2, 2999108, 4369460, 0, 0, 0⟩, ⟨3, 245, 2, 4369461, 4434613, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 10 8 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 8 3 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 20447⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 344522⟩
  | _ => ⟨323, 109, 54, 4200000, 20447⟩
private def bonds : List AQInterval := [⟨0, 278, 5, 1431623, 2130656, 111715849700, 110057620400, 0⟩, ⟨1, 207, 3, 2130657, 2613442, 28213802610, 27973138431, 0⟩, ⟨2, 208, 3, 2613443, 3195655, 0, 0, 0⟩, ⟨1, 203, 2, 3195656, 4434613, 43208635118, 42966920523, 0⟩]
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
  | 0 => (696150, 125591206, 45586112, 26808382900)
  | 1 => (231472, 30147008, 10039568, 4686582800)
  | 2 => (231472, 30147008, 10039568, 4686582800)
  | _ => (696150, 125591206, 45586112, 26808382900)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 8) (b.u - 3)
  | 0, _ => groupStats_312_101_51.symm
  | 1, _ => groupStats_228_67_31.symm
  | 2, _ => groupStats_228_67_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 11 8 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 8 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 45470⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 344509⟩
  | 3 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨323, 109, 54, 4200000, 45470⟩
private def bonds : List AQInterval := [⟨0, 281, 5, 1562694, 2252529, 44885449700, 43233537464, 0⟩, ⟨1, 212, 3, 2252530, 2705004, 15503393911, 15260853113, 0⟩, ⟨2, 210, 3, 2705005, 3317619, 0, 0, 0⟩, ⟨3, 201, 2, 3317620, 4434613, 5813480399, 5576405140, 0⟩]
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
  | 0 => (693498, 124763782, 45407986, 26550226612)
  | 1 => (230288, 29877056, 9987008, 4625033744)
  | 2 => (230288, 29877056, 9987008, 4625033744)
  | 3 => (230288, 29877056, 9987008, 4625033744)
  | _ => (693498, 124763782, 45407986, 26550226612)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 8) (b.u - 3)
  | 0, _ => groupStats_311_101_51.symm
  | 1, _ => groupStats_227_67_31.symm
  | 2, _ => groupStats_227_67_31.symm
  | 3, _ => groupStats_227_67_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 12 8 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 8 3 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 9325⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 344492⟩
  | 3 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨323, 109, 54, 4200000, 9325⟩
private def bonds : List AQInterval := [⟨0, 288, 5, 1693765, 2340090, 0, 0, 0⟩, ⟨1, 214, 3, 2340091, 2791037, 0, 0, 0⟩, ⟨2, 212, 3, 2791038, 3410569, 0, 0, 0⟩, ⟨3, 200, 2, 3410570, 4399621, 0, 0, 0⟩, ⟨3, 222, 2, 4399622, 4434613, 0, 0, 0⟩]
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
  | 0 => (690846, 123939010, 45229860, 26293722520)
  | 1 => (229104, 29608288, 9934448, 4564023408)
  | 2 => (229104, 29608288, 9934448, 4564023408)
  | 3 => (229104, 29608288, 9934448, 4564023408)
  | _ => (690846, 123939010, 45229860, 26293722520)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 8) (b.u - 3)
  | 0, _ => groupStats_310_101_51.symm
  | 1, _ => groupStats_226_67_31.symm
  | 2, _ => groupStats_226_67_31.symm
  | 3, _ => groupStats_226_67_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 13 8 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 8 3 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 344479⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 206, 3, 1824836, 2491237, 45541793911, 45295526474, 0⟩, ⟨0, 218, 3, 2491238, 2943576, 4082580955, 3836313518, 0⟩, ⟨1, 215, 3, 2943577, 3600574, 0, 0, 0⟩, ⟨2, 203, 2, 3600575, 4434613, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 14 8 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 8 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 344493⟩
  | 2 => ⟨239, 75, 34, 3200000, 30515⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 209, 3, 1955907, 2622468, 35799777600, 35440805154, 0⟩, ⟨0, 221, 3, 2622469, 3030211, 0, 0, 0⟩, ⟨1, 216, 3, 3030212, 3686127, 0, 0, 0⟩, ⟨2, 232, 3, 3686128, 4434613, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 15 8 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 8 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 344564⟩
  | 2 => ⟨239, 75, 34, 3200000, 344476⟩
  | 3 => ⟨239, 75, 34, 3200000, 344594⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 213, 3, 2086978, 2697099, 29236376927, 28878218753, 0⟩, ⟨1, 208, 3, 2697100, 3116981, 0, 0, 0⟩, ⟨2, 218, 3, 3116982, 3773992, 0, 0, 0⟩, ⟨3, 225, 3, 3773993, 4434613, 0, 0, 0⟩]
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
  | 0 => (225552, 28809088, 9776768, 4384201040)
  | 1 => (225552, 28809088, 9776768, 4384201040)
  | 2 => (225552, 28809088, 9776768, 4384201040)
  | 3 => (225552, 28809088, 9776768, 4384201040)
  | _ => (225552, 28809088, 9776768, 4384201040)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 8) (b.u - 3)
  | 0, _ => groupStats_223_67_31.symm
  | 1, _ => groupStats_223_67_31.symm
  | 2, _ => groupStats_223_67_31.symm
  | 3, _ => groupStats_223_67_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 16 8 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 16 8 3 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 229791⟩
  | 2 => ⟨239, 75, 34, 3200000, 229752⟩
  | 3 => ⟨239, 75, 34, 3200000, 344735⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 217, 3, 2218049, 2807810, 14229506975, 13873210591, 0⟩, ⟨1, 211, 3, 2807811, 3286171, 0, 0, 0⟩, ⟨2, 221, 3, 3286172, 3939359, 0, 0, 0⟩, ⟨3, 223, 3, 3939360, 4434613, 0, 0, 0⟩]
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
  | 0 => (224368, 28545056, 9724208, 4325321904)
  | 1 => (224368, 28545056, 9724208, 4325321904)
  | 2 => (224368, 28545056, 9724208, 4325321904)
  | 3 => (224368, 28545056, 9724208, 4325321904)
  | _ => (224368, 28545056, 9724208, 4325321904)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 8) (b.u - 3)
  | 0, _ => groupStats_222_67_31.symm
  | 1, _ => groupStats_222_67_31.symm
  | 2, _ => groupStats_222_67_31.symm
  | 3, _ => groupStats_222_67_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 17 8 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 8 3 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 45639⟩
  | 2 => ⟨239, 75, 34, 3200000, 45666⟩
  | 3 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 221, 3, 2349120, 2954908, 0, 0, 0⟩, ⟨1, 214, 3, 2954909, 3489130, 0, 0, 0⟩, ⟨2, 216, 3, 3489131, 4161228, 0, 0, 0⟩, ⟨3, 209, 2, 4161229, 4434613, 19449691227, 19210924226, 0⟩]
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
  | 0 => (223184, 28282208, 9671648, 4266969648)
  | 1 => (223184, 28282208, 9671648, 4266969648)
  | 2 => (223184, 28282208, 9671648, 4266969648)
  | 3 => (223184, 28282208, 9671648, 4266969648)
  | _ => (223184, 28282208, 9671648, 4266969648)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 8) (b.u - 3)
  | 0, _ => groupStats_221_67_31.symm
  | 1, _ => groupStats_221_67_31.symm
  | 2, _ => groupStats_221_67_31.symm
  | 3, _ => groupStats_221_67_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 18 8 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 18 8 3 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 4293⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 299, 4, 2480191, 3059895, 225449454514, 224496986009, 0⟩, ⟨1, 193, 2, 3059896, 3612091, 83519644260, 83368053780, 0⟩, ⟨2, 215, 2, 3612092, 4313475, 81282797386, 81112875431, 0⟩, ⟨3, 211, 2, 4313476, 4434613, 11788432500, 11641072452, 0⟩]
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
  | 0 => (674934, 119046070, 44161104, 24789097060)
  | 1 => (222000, 28020544, 9619088, 4209141904)
  | 2 => (222000, 28020544, 9619088, 4209141904)
  | 3 => (222000, 28020544, 9619088, 4209141904)
  | _ => (674934, 119046070, 44161104, 24789097060)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 8) (b.u - 3)
  | 0, _ => groupStats_304_101_51.symm
  | 1, _ => groupStats_220_67_31.symm
  | 2, _ => groupStats_220_67_31.symm
  | 3, _ => groupStats_220_67_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 19 8 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 19 8 3 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 6364⟩
  | 1 => ⟨323, 109, 54, 4200000, 228810⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 6364⟩
private def bonds : List AQInterval := [⟨0, 290, 4, 2611262, 3014158, 119118208691, 118236999304, 0⟩, ⟨1, 286, 4, 3014159, 3512720, 0, 0, 0⟩, ⟨2, 210, 2, 3512721, 4137857, 86457206106, 86290104042, 0⟩, ⟨2, 224, 2, 4137858, 4434613, 53589988735, 53420067971, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_109_54, tailRank_109_54)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_109_54.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_323_109_54.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_101_51, tailRank_101_51)
  | 1 => (baseRank_101_51, tailRank_101_51)
  | 2 => (baseRank_67_31, tailRank_67_31)
  | _ => (baseRank_101_51, tailRank_101_51)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 3)
  | 0, _ => rank_eq_101_51.symm
  | 1, _ => rank_eq_101_51.symm
  | 2, _ => rank_eq_67_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (672282, 118239862, 43982978, 24544009828)
  | 1 => (672282, 118239862, 43982978, 24544009828)
  | 2 => (220816, 27760064, 9566528, 4151836304)
  | _ => (672282, 118239862, 43982978, 24544009828)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 8) (b.u - 3)
  | 0, _ => groupStats_303_101_51.symm
  | 1, _ => groupStats_303_101_51.symm
  | 2, _ => groupStats_219_67_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 20 8 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 8 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨323, 109, 54, 4200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | 3 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 297, 4, 2742333, 2959030, 75370972615, 74479576208, 0⟩, ⟨1, 303, 4, 2959031, 3384868, 29196148712, 28299627432, 0⟩, ⟨2, 203, 2, 3384869, 3956256, 87833220744, 87671759256, 0⟩, ⟨3, 219, 2, 3956257, 4434613, 58549997386, 58382895719, 0⟩]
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
  | 0 => (baseRank_101_51, tailRank_101_51)
  | 1 => (baseRank_101_51, tailRank_101_51)
  | 2 => (baseRank_67_31, tailRank_67_31)
  | 3 => (baseRank_67_31, tailRank_67_31)
  | _ => (baseRank_101_51, tailRank_101_51)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 3)
  | 0, _ => rank_eq_101_51.symm
  | 1, _ => rank_eq_101_51.symm
  | 2, _ => rank_eq_67_31.symm
  | 3, _ => rank_eq_67_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (669630, 117436306, 43804852, 24300532360)
  | 1 => (669630, 117436306, 43804852, 24300532360)
  | 2 => (219632, 27500768, 9513968, 4095050480)
  | 3 => (219632, 27500768, 9513968, 4095050480)
  | _ => (669630, 117436306, 43804852, 24300532360)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 8) (b.u - 3)
  | 0, _ => groupStats_302_101_51.symm
  | 1, _ => groupStats_302_101_51.symm
  | 2, _ => groupStats_218_67_31.symm
  | 3, _ => groupStats_218_67_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 21 8 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 8 3 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨323, 109, 54, 4200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 20458⟩
  | 3 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 301, 4, 2873404, 2948274, 19678972615, 18792840428, 0⟩, ⟨1, 303, 4, 2948275, 3358603, 27574948712, 26678580674, 0⟩, ⟨2, 202, 2, 3358604, 3916016, 85865223681, 85705172337, 0⟩, ⟨3, 218, 2, 3916017, 4434613, 71967594494, 71797680082, 0⟩]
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
  | 0 => (baseRank_101_51, tailRank_101_51)
  | 1 => (baseRank_101_51, tailRank_101_51)
  | 2 => (baseRank_67_31, tailRank_67_31)
  | 3 => (baseRank_67_31, tailRank_67_31)
  | _ => (baseRank_101_51, tailRank_101_51)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 3)
  | 0, _ => rank_eq_101_51.symm
  | 1, _ => rank_eq_101_51.symm
  | 2, _ => rank_eq_67_31.symm
  | 3, _ => rank_eq_67_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (666978, 116635402, 43626726, 24058659352)
  | 1 => (666978, 116635402, 43626726, 24058659352)
  | 2 => (218448, 27242656, 9461408, 4038782064)
  | 3 => (218448, 27242656, 9461408, 4038782064)
  | _ => (666978, 116635402, 43626726, 24058659352)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 8) (b.u - 3)
  | 0, _ => groupStats_301_101_51.symm
  | 1, _ => groupStats_301_101_51.symm
  | 2, _ => groupStats_217_67_31.symm
  | 3, _ => groupStats_217_67_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 22 8 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 8 3 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 306, 4, 3004475, 3514384, 0, 0, 0⟩, ⟨1, 206, 2, 3514385, 4050432, 78441217809, 78279756321, 0⟩, ⟨1, 221, 2, 4050433, 4434613, 62690791610, 62520883153, 0⟩]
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
  | 0 => (664326, 115837150, 43448600, 23818385500)
  | 1 => (217264, 26985728, 9408848, 3983028688)
  | _ => (664326, 115837150, 43448600, 23818385500)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 8) (b.u - 3)
  | 0, _ => groupStats_300_101_51.symm
  | 1, _ => groupStats_216_67_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 23 8 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 8 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 13774⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 13774⟩
private def bonds : List AQInterval := [⟨0, 309, 4, 3135546, 3713472, 0, 0, 0⟩, ⟨1, 214, 2, 3713473, 4333578, 79087600286, 78919101973, 0⟩, ⟨1, 224, 2, 4333579, 4434613, 37900394494, 37734706544, 0⟩]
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
  | 0 => (661674, 115041550, 43270474, 23579705500)
  | 1 => (216080, 26729984, 9356288, 3927787984)
  | _ => (661674, 115041550, 43270474, 23579705500)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 8) (b.u - 3)
  | 0, _ => groupStats_299_101_51.symm
  | 1, _ => groupStats_215_67_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 24 8 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 8 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 268, 3, 3266617, 3872763, 25314974801, 24902945572, 0⟩, ⟨1, 217, 2, 3872764, 4434613, 69740397386, 69571907410, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_88_43, tailRank_88_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_88_43, tailRank_88_43)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_88_43.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_284_88_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_80_40, tailRank_80_40)
  | 1 => (baseRank_67_31, tailRank_67_31)
  | _ => (baseRank_80_40, tailRank_80_40)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 3)
  | 0, _ => rank_eq_80_40.symm
  | 1, _ => rank_eq_67_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (369820, 55052750, 19192920, 9738554110)
  | 1 => (214896, 26475424, 9303728, 3873057584)
  | _ => (369820, 55052750, 19192920, 9738554110)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 8) (b.u - 3)
  | 0, _ => groupStats_259_80_40.symm
  | 1, _ => groupStats_214_67_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 25 8 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 8 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p25

namespace p26
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 271, 3, 3397688, 4006705, 18406536648, 17821931916, 0⟩, ⟨1, 217, 2, 4006706, 4434613, 54338803193, 54174529357, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_88_43, tailRank_88_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_88_43, tailRank_88_43)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_88_43.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_284_88_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_80_40, tailRank_80_40)
  | 1 => (baseRank_67_31, tailRank_67_31)
  | _ => (baseRank_80_40, tailRank_80_40)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 3)
  | 0, _ => rank_eq_80_40.symm
  | 1, _ => rank_eq_67_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (368139, 54617371, 19103540, 9625790949)
  | 1 => (213712, 26222048, 9251168, 3818835120)
  | _ => (368139, 54617371, 19103540, 9625790949)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 26) (b.w - 8) (b.u - 3)
  | 0, _ => groupStats_258_80_40.symm
  | 1, _ => groupStats_213_67_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 26 8 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 26 8 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p26

namespace p27
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 274, 3, 3528759, 4081780, 4958536648, 4376601344, 0⟩, ⟨1, 219, 2, 4081781, 4434613, 58284397386, 58117328670, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_88_43, tailRank_88_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_88_43, tailRank_88_43)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_88_43.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_284_88_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_80_40, tailRank_80_40)
  | 1 => (baseRank_67_31, tailRank_67_31)
  | _ => (baseRank_80_40, tailRank_80_40)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 3)
  | 0, _ => rank_eq_80_40.symm
  | 1, _ => rank_eq_67_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (366458, 54183673, 19014160, 9513896865)
  | 1 => (212528, 25969856, 9198608, 3765118224)
  | _ => (366458, 54183673, 19014160, 9513896865)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 27) (b.w - 8) (b.u - 3)
  | 0, _ => groupStats_257_80_40.symm
  | 1, _ => groupStats_212_67_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 27 8 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 27 8 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p27

namespace p28
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 288, 3, 3659830, 4226683, 123989025672, 123428034897, 0⟩, ⟨1, 222, 2, 4226684, 4434613, 48914794494, 48747740070, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_100_47, tailRank_100_47)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_100_47, tailRank_100_47)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_100_47.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_305_100_47.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_92_44, tailRank_92_44)
  | 1 => (baseRank_67_31, tailRank_67_31)
  | _ => (baseRank_92_44, tailRank_92_44)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 3)
  | 0, _ => rank_eq_92_44.symm
  | 1, _ => rank_eq_67_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (511560, 82210485, 30451410, 15600122895)
  | 1 => (211344, 25718848, 9146048, 3711904528)
  | _ => (511560, 82210485, 30451410, 15600122895)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 28) (b.w - 8) (b.u - 3)
  | 0, _ => groupStats_277_92_44.symm
  | 1, _ => groupStats_211_67_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 28 8 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 28 8 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p28

namespace p29
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 292, 3, 3790901, 4434613, 98859418172, 98298567538, 0⟩]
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
  | 0 => (baseRank_92_44, tailRank_92_44)
  | _ => (baseRank_92_44, tailRank_92_44)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 3)
  | 0, _ => rank_eq_92_44.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (509355, 81599700, 30316650, 15430935450)
  | _ => (509355, 81599700, 30316650, 15430935450)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 29) (b.w - 8) (b.u - 3)
  | 0, _ => groupStats_276_92_44.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 1481 2030 4434613 (323, 109, 54, 4200000) 29 8 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 29 8 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p29

namespace p30
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 296, 3, 3921972, 4434613, 210933320134, 209924780217, 0⟩]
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
  | 0 => (645762, 110323642, 42201718, 22180799368)
  | _ => (645762, 110323642, 42201718, 22180799368)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 30) (b.w - 8) (b.u - 3)
  | 0, _ => groupStats_293_101_51.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 1481 2030 4434613 (323, 109, 54, 4200000) 30 8 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 30 8 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p30

namespace p31
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 299, 3, 4053043, 4434613, 193454561040, 192785607703, 0⟩]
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
  | 0 => (643110, 109546606, 42023592, 21953127820)
  | _ => (643110, 109546606, 42023592, 21953127820)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 31) (b.w - 8) (b.u - 3)
  | 0, _ => groupStats_292_101_51.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 1481 2030 4434613 (323, 109, 54, 4200000) 31 8 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 31 8 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 302, 3, 4184114, 4434613, 148900961040, 148236219079, 0⟩]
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
  | 0 => (640458, 108772222, 41845466, 21727007692)
  | _ => (640458, 108772222, 41845466, 21727007692)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 32) (b.w - 8) (b.u - 3)
  | 0, _ => groupStats_291_101_51.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 1481 2030 4434613 (323, 109, 54, 4200000) 32 8 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 32 8 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p32

namespace p33
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 306, 3, 4315185, 4434613, 109769551990, 109104916028, 0⟩]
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
  | 0 => (637806, 108000490, 41667340, 21502433680)
  | _ => (637806, 108000490, 41667340, 21502433680)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 33) (b.w - 8) (b.u - 3)
  | 0, _ => groupStats_290_101_51.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 1481 2030 4434613 (323, 109, 54, 4200000) 33 8 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 33 8 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p33

theorem choose (d : Nat) (hd : 8 - 3 ≤ d) (hdHi : d ≤ 33)
    (hLive : lamStartExact d 8 1481 2030 ≤ 4434613) : HasBook d 8 3 := by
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
  | 26 => exact p26.offer
  | 27 => exact p27.offer
  | 28 => exact p28.offer
  | 29 => exact p29.offer
  | 30 => exact p30.offer
  | 31 => exact p31.offer
  | 32 => exact p32.offer
  | 33 => exact p33.offer
  | _ + 34 => omega

end R8H3

end Koala7000.Anchor25QCert.UpperLow7040

end BundlePiece5

section BundlePiece6

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.UpperLow7040

namespace R8H4

namespace p4
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 344520⟩
  | 2 => ⟨239, 75, 34, 3200000, 344668⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 195, 4, 514126, 1285115, 1433262168, 960376306, 0⟩, ⟨1, 193, 4, 1285116, 1690066, 0, 0, 0⟩, ⟨2, 197, 4, 1690067, 2249895, 0, 0, 0⟩, ⟨0, 200, 2, 2249896, 4434613, 0, 0, 0⟩]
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
  | 0 => (baseRank_67_30, tailRank_67_30)
  | 1 => (baseRank_67_30, tailRank_67_30)
  | 2 => (baseRank_67_30, tailRank_67_30)
  | _ => (baseRank_67_30, tailRank_67_30)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 4)
  | 0, _ => rank_eq_67_30.symm
  | 1, _ => rank_eq_67_30.symm
  | 2, _ => rank_eq_67_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (238545, 31906719, 10329138, 5106660039)
  | 1 => (238545, 31906719, 10329138, 5106660039)
  | 2 => (238545, 31906719, 10329138, 5106660039)
  | _ => (238545, 31906719, 10329138, 5106660039)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 4) (b.w - 8) (b.u - 4)
  | 0, _ => groupStats_235_67_30.symm
  | 1, _ => groupStats_235_67_30.symm
  | 2, _ => groupStats_235_67_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 4 8 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 4 8 4 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p4

namespace p5
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 199, 4, 645197, 1376726, 0, 0, 0⟩, ⟨0, 196, 3, 1376727, 1816856, 79842598255, 79593799943, 0⟩, ⟨0, 208, 3, 1816857, 2375374, 38258585260, 38009786948, 0⟩, ⟨0, 201, 2, 2375375, 4434613, 0, 0, 0⟩]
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
  | 0 => (baseRank_67_30, tailRank_67_30)
  | _ => (baseRank_67_30, tailRank_67_30)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 4)
  | 0, _ => rank_eq_67_30.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (237367, 31629889, 10276965, 5041604989)
  | _ => (237367, 31629889, 10276965, 5041604989)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 5) (b.w - 8) (b.u - 4)
  | 0, _ => groupStats_234_67_30.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 1481 2030 4434613 (323, 109, 54, 4200000) 5 8 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 5 8 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p5

namespace p6
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 229806⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 257, 5, 776268, 1361897, 0, 0, 0⟩, ⟨1, 186, 3, 1361898, 1869976, 69474642135, 69244550463, 0⟩, ⟨2, 209, 3, 1869977, 2418501, 39548180955, 39297513567, 0⟩, ⟨2, 183, 1, 2418502, 4434613, 304099005243, 303983959407, 0⟩]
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
  | 0 => (baseRank_85_39, tailRank_85_39)
  | 1 => (baseRank_67_30, tailRank_67_30)
  | 2 => (baseRank_67_30, tailRank_67_30)
  | _ => (baseRank_85_39, tailRank_85_39)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 4)
  | 0, _ => rank_eq_85_39.symm
  | 1, _ => rank_eq_67_30.symm
  | 2, _ => rank_eq_67_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (474700, 79570060, 26143320, 15934838640)
  | 1 => (236189, 31354237, 10224792, 4977102421)
  | 2 => (236189, 31354237, 10224792, 4977102421)
  | _ => (474700, 79570060, 26143320, 15934838640)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 6) (b.w - 8) (b.u - 4)
  | 0, _ => groupStats_294_85_39.symm
  | 1, _ => groupStats_233_67_30.symm
  | 2, _ => groupStats_233_67_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 6 8 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 6 8 4 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p6

namespace p7
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 344523⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 262, 5, 907339, 1480596, 69884682240, 68558861040, 0⟩, ⟨1, 189, 3, 1480597, 1988789, 54396242135, 54168021127, 0⟩, ⟨2, 212, 3, 1988790, 2519108, 24469780955, 24220984231, 0⟩, ⟨3, 191, 2, 2519109, 4143445, 0, 0, 0⟩, ⟨3, 241, 2, 4143446, 4434613, 0, 0, 0⟩]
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
  | 0 => (baseRank_92_43, tailRank_92_43)
  | 1 => (baseRank_67_30, tailRank_67_30)
  | 2 => (baseRank_67_30, tailRank_67_30)
  | 3 => (baseRank_67_30, tailRank_67_30)
  | _ => (baseRank_92_43, tailRank_92_43)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 4)
  | 0, _ => rank_eq_92_43.symm
  | 1, _ => rank_eq_67_30.symm
  | 2, _ => rank_eq_67_30.symm
  | 3, _ => rank_eq_67_30.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (556600, 95328750, 33167530, 19398371850)
  | 1 => (235011, 31079763, 10172619, 4913149979)
  | 2 => (235011, 31079763, 10172619, 4913149979)
  | 3 => (235011, 31079763, 10172619, 4913149979)
  | _ => (556600, 95328750, 33167530, 19398371850)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 7) (b.w - 8) (b.u - 4)
  | 0, _ => groupStats_298_92_43.symm
  | 1, _ => groupStats_232_67_30.symm
  | 2, _ => groupStats_232_67_30.symm
  | 3, _ => groupStats_232_67_30.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 7 8 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 7 8 4 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p7

namespace p8
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 266, 5, 1038410, 1626358, 27644682240, 26324101440, 0⟩, ⟨1, 204, 3, 1626359, 2122280, 52047389579, 51798595237, 0⟩, ⟨2, 209, 3, 2122281, 2620999, 20706593911, 20463407591, 0⟩, ⟨1, 192, 2, 2621000, 3855398, 22440409756, 22201271718, 0⟩, ⟨1, 215, 2, 3855399, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_100_47, tailRank_100_47)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_100_47, tailRank_100_47)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_100_47.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_305_100_47.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_92_43, tailRank_92_43)
  | 1 => (baseRank_67_30, tailRank_67_30)
  | 2 => (baseRank_67_30, tailRank_67_30)
  | _ => (baseRank_92_43, tailRank_92_43)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 4)
  | 0, _ => rank_eq_92_43.symm
  | 1, _ => rank_eq_67_30.symm
  | 2, _ => rank_eq_67_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (554400, 94673150, 33033220, 19203003050)
  | 1 => (233833, 30806467, 10120446, 4849745307)
  | 2 => (233833, 30806467, 10120446, 4849745307)
  | _ => (554400, 94673150, 33033220, 19203003050)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 8) (b.w - 8) (b.u - 4)
  | 0, _ => groupStats_297_92_43.symm
  | 1, _ => groupStats_231_67_30.symm
  | 2, _ => groupStats_231_67_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 8 8 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 8 8 4 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p8

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 245, 4, 1169481, 1829594, 62526048864, 61739036064, 0⟩, ⟨1, 208, 3, 1829595, 2336877, 38191385260, 37942595285, 0⟩, ⟨1, 215, 3, 2336878, 2854456, 0, 0, 0⟩, ⟨2, 195, 2, 2854457, 4371006, 0, 0, 0⟩, ⟨2, 243, 2, 4371007, 4434613, 0, 0, 0⟩]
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
  | 0 => (baseRank_80_39, tailRank_80_39)
  | 1 => (baseRank_67_30, tailRank_67_30)
  | 2 => (baseRank_67_30, tailRank_67_30)
  | _ => (baseRank_80_39, tailRank_80_39)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 4)
  | 0, _ => rank_eq_80_39.symm
  | 1, _ => rank_eq_67_30.symm
  | 2, _ => rank_eq_67_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (396480, 62210260, 20604120, 11656752940)
  | 1 => (232655, 30534349, 10068273, 4786886049)
  | 2 => (232655, 30534349, 10068273, 4786886049)
  | _ => (396480, 62210260, 20604120, 11656752940)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 8) (b.u - 4)
  | 0, _ => groupStats_275_80_39.symm
  | 1, _ => groupStats_230_67_30.symm
  | 2, _ => groupStats_230_67_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 9 8 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 9 8 4 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 9324⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 344548⟩
  | _ => ⟨323, 109, 54, 4200000, 9324⟩
private def bonds : List AQInterval := [⟨0, 278, 5, 1300552, 1988955, 176720534021, 175566035789, 0⟩, ⟨1, 204, 3, 1988956, 2486924, 15138615731, 14904782731, 0⟩, ⟨2, 205, 3, 2486925, 3014869, 0, 0, 0⟩, ⟨1, 201, 2, 3014870, 4434613, 26032053948, 25792470322, 0⟩]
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
  | 0 => (baseRank_101_50, tailRank_101_50)
  | 1 => (baseRank_67_30, tailRank_67_30)
  | 2 => (baseRank_67_30, tailRank_67_30)
  | _ => (baseRank_101_50, tailRank_101_50)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 4)
  | 0, _ => rank_eq_101_50.symm
  | 1, _ => rank_eq_67_30.symm
  | 2, _ => rank_eq_67_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (698802, 126421282, 45764238, 27068196688)
  | 1 => (231477, 30263409, 10016100, 4724569849)
  | 2 => (231477, 30263409, 10016100, 4724569849)
  | _ => (698802, 126421282, 45764238, 27068196688)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 8) (b.u - 4)
  | 0, _ => groupStats_313_101_50.symm
  | 1, _ => groupStats_229_67_30.symm
  | 2, _ => groupStats_229_67_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 10 8 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 8 4 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 20447⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 344533⟩
  | 3 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨323, 109, 54, 4200000, 20447⟩
private def bonds : List AQInterval := [⟨0, 278, 5, 1431623, 2134538, 111715849700, 110057620400, 0⟩, ⟨1, 207, 3, 2134539, 2575690, 18383402610, 18143958015, 0⟩, ⟨2, 207, 3, 2575691, 3134733, 0, 0, 0⟩, ⟨3, 198, 2, 3134734, 4368618, 0, 0, 0⟩, ⟨3, 219, 2, 4368619, 4434613, 0, 0, 0⟩]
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
  | 0 => (baseRank_101_50, tailRank_101_50)
  | 1 => (baseRank_67_30, tailRank_67_30)
  | 2 => (baseRank_67_30, tailRank_67_30)
  | 3 => (baseRank_67_30, tailRank_67_30)
  | _ => (baseRank_101_50, tailRank_101_50)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 4)
  | 0, _ => rank_eq_101_50.symm
  | 1, _ => rank_eq_67_30.symm
  | 2, _ => rank_eq_67_30.symm
  | 3, _ => rank_eq_67_30.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (696150, 125591206, 45586112, 26808382900)
  | 1 => (230299, 29993647, 9963927, 4662794351)
  | 2 => (230299, 29993647, 9963927, 4662794351)
  | 3 => (230299, 29993647, 9963927, 4662794351)
  | _ => (696150, 125591206, 45586112, 26808382900)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 8) (b.u - 4)
  | 0, _ => groupStats_312_101_50.symm
  | 1, _ => groupStats_228_67_30.symm
  | 2, _ => groupStats_228_67_30.symm
  | 3, _ => groupStats_228_67_30.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 11 8 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 8 4 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 45470⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 344508⟩
  | _ => ⟨323, 109, 54, 4200000, 45470⟩
private def bonds : List AQInterval := [⟨0, 281, 5, 1562694, 2247035, 44885449700, 43233537464, 0⟩, ⟨1, 212, 3, 2247036, 2704215, 5596193911, 5354882225, 0⟩, ⟨2, 210, 3, 2704216, 3319360, 0, 0, 0⟩, ⟨1, 215, 2, 3319361, 4434613, 105346785870, 105169306623, 0⟩]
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
  | 0 => (baseRank_101_50, tailRank_101_50)
  | 1 => (baseRank_67_30, tailRank_67_30)
  | 2 => (baseRank_67_30, tailRank_67_30)
  | _ => (baseRank_101_50, tailRank_101_50)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 4)
  | 0, _ => rank_eq_101_50.symm
  | 1, _ => rank_eq_67_30.symm
  | 2, _ => rank_eq_67_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (693498, 124763782, 45407986, 26550226612)
  | 1 => (229121, 29725063, 9911754, 4601557199)
  | 2 => (229121, 29725063, 9911754, 4601557199)
  | _ => (693498, 124763782, 45407986, 26550226612)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 8) (b.u - 4)
  | 0, _ => groupStats_311_101_50.symm
  | 1, _ => groupStats_227_67_30.symm
  | 2, _ => groupStats_227_67_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 12 8 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 8 4 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 344508⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 204, 3, 1693765, 2367926, 47224786685, 46864396824, 0⟩, ⟨0, 215, 3, 2367927, 2822012, 0, 0, 0⟩, ⟨1, 212, 3, 2822013, 3456544, 0, 0, 0⟩, ⟨2, 202, 2, 3456545, 4434613, 0, 0, 0⟩]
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
  | 0 => (baseRank_67_30, tailRank_67_30)
  | 1 => (baseRank_67_30, tailRank_67_30)
  | 2 => (baseRank_67_30, tailRank_67_30)
  | _ => (baseRank_67_30, tailRank_67_30)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 4)
  | 0, _ => rank_eq_67_30.symm
  | 1, _ => rank_eq_67_30.symm
  | 2, _ => rank_eq_67_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (227943, 29457657, 9859581, 4540856037)
  | 1 => (227943, 29457657, 9859581, 4540856037)
  | 2 => (227943, 29457657, 9859581, 4540856037)
  | _ => (227943, 29457657, 9859581, 4540856037)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 8) (b.u - 4)
  | 0, _ => groupStats_226_67_30.symm
  | 1, _ => groupStats_226_67_30.symm
  | 2, _ => groupStats_226_67_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 13 8 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 8 4 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 344496⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 207, 3, 1824836, 2506219, 35735713705, 35376749208, 0⟩, ⟨0, 218, 3, 2506220, 2918510, 0, 0, 0⟩, ⟨1, 214, 3, 2918511, 3564400, 0, 0, 0⟩, ⟨2, 202, 2, 3564401, 4434613, 0, 0, 0⟩]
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
  | 0 => (baseRank_67_30, tailRank_67_30)
  | 1 => (baseRank_67_30, tailRank_67_30)
  | 2 => (baseRank_67_30, tailRank_67_30)
  | _ => (baseRank_67_30, tailRank_67_30)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 4)
  | 0, _ => rank_eq_67_30.symm
  | 1, _ => rank_eq_67_30.symm
  | 2, _ => rank_eq_67_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (226765, 29191429, 9807408, 4480688509)
  | 1 => (226765, 29191429, 9807408, 4480688509)
  | 2 => (226765, 29191429, 9807408, 4480688509)
  | _ => (226765, 29191429, 9807408, 4480688509)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 8) (b.u - 4)
  | 0, _ => groupStats_225_67_30.symm
  | 1, _ => groupStats_225_67_30.symm
  | 2, _ => groupStats_225_67_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 14 8 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 8 4 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 344479⟩
  | 2 => ⟨239, 75, 34, 3200000, 344594⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 211, 3, 1955907, 2607342, 28817122277, 28459016117, 0⟩, ⟨0, 221, 3, 2607343, 3003149, 0, 0, 0⟩, ⟨1, 216, 3, 3003150, 3654377, 0, 0, 0⟩, ⟨2, 223, 3, 3654378, 4434613, 0, 0, 0⟩]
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
  | 0 => (baseRank_67_30, tailRank_67_30)
  | 1 => (baseRank_67_30, tailRank_67_30)
  | 2 => (baseRank_67_30, tailRank_67_30)
  | _ => (baseRank_67_30, tailRank_67_30)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 4)
  | 0, _ => rank_eq_67_30.symm
  | 1, _ => rank_eq_67_30.symm
  | 2, _ => rank_eq_67_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (225587, 28926379, 9755235, 4421052259)
  | 1 => (225587, 28926379, 9755235, 4421052259)
  | 2 => (225587, 28926379, 9755235, 4421052259)
  | _ => (225587, 28926379, 9755235, 4421052259)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 8) (b.u - 4)
  | 0, _ => groupStats_224_67_30.symm
  | 1, _ => groupStats_224_67_30.symm
  | 2, _ => groupStats_224_67_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 15 8 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 8 4 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 153316⟩
  | 2 => ⟨239, 75, 34, 3200000, 229768⟩
  | 3 => ⟨239, 75, 34, 3200000, 229838⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 214, 3, 2086978, 2649753, 14754306975, 14397945483, 0⟩, ⟨1, 207, 3, 2649754, 3037860, 0, 0, 0⟩, ⟨2, 216, 3, 3037861, 3668853, 0, 0, 0⟩, ⟨3, 223, 3, 3668854, 4434613, 0, 0, 0⟩]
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
  | 0 => (baseRank_67_30, tailRank_67_30)
  | 1 => (baseRank_67_30, tailRank_67_30)
  | 2 => (baseRank_67_30, tailRank_67_30)
  | 3 => (baseRank_67_30, tailRank_67_30)
  | _ => (baseRank_67_30, tailRank_67_30)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 4)
  | 0, _ => rank_eq_67_30.symm
  | 1, _ => rank_eq_67_30.symm
  | 2, _ => rank_eq_67_30.symm
  | 3, _ => rank_eq_67_30.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (224409, 28662507, 9703062, 4361944931)
  | 1 => (224409, 28662507, 9703062, 4361944931)
  | 2 => (224409, 28662507, 9703062, 4361944931)
  | 3 => (224409, 28662507, 9703062, 4361944931)
  | _ => (224409, 28662507, 9703062, 4361944931)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 8) (b.u - 4)
  | 0, _ => groupStats_223_67_30.symm
  | 1, _ => groupStats_223_67_30.symm
  | 2, _ => groupStats_223_67_30.symm
  | 3, _ => groupStats_223_67_30.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 16 8 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 16 8 4 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 68308⟩
  | 2 => ⟨239, 75, 34, 3200000, 30556⟩
  | 3 => ⟨239, 75, 34, 3200000, 30564⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 218, 3, 2218049, 2825780, 0, 0, 0⟩, ⟨1, 211, 3, 2825781, 3315108, 0, 0, 0⟩, ⟨2, 210, 3, 3315109, 3980829, 0, 0, 0⟩, ⟨3, 218, 3, 3980830, 4434613, 0, 0, 0⟩]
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
  | 0 => (baseRank_67_30, tailRank_67_30)
  | 1 => (baseRank_67_30, tailRank_67_30)
  | 2 => (baseRank_67_30, tailRank_67_30)
  | 3 => (baseRank_67_30, tailRank_67_30)
  | _ => (baseRank_67_30, tailRank_67_30)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 4)
  | 0, _ => rank_eq_67_30.symm
  | 1, _ => rank_eq_67_30.symm
  | 2, _ => rank_eq_67_30.symm
  | 3, _ => rank_eq_67_30.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (223231, 28399813, 9650889, 4303364169)
  | 1 => (223231, 28399813, 9650889, 4303364169)
  | 2 => (223231, 28399813, 9650889, 4303364169)
  | 3 => (223231, 28399813, 9650889, 4303364169)
  | _ => (223231, 28399813, 9650889, 4303364169)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 8) (b.u - 4)
  | 0, _ => groupStats_222_67_30.symm
  | 1, _ => groupStats_222_67_30.symm
  | 2, _ => groupStats_222_67_30.symm
  | 3, _ => groupStats_222_67_30.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 17 8 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 8 4 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 30539⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 287, 4, 2349120, 2958135, 24931745792, 23874931792, 0⟩, ⟨1, 194, 2, 2958136, 3493699, 94338835440, 94182401163, 0⟩, ⟨2, 210, 2, 3493700, 4181654, 79631606106, 79465350843, 0⟩, ⟨3, 210, 2, 4181655, 4434613, 18978829560, 18829410273, 0⟩]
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
  | 0 => (baseRank_92_43, tailRank_92_43)
  | 1 => (baseRank_67_30, tailRank_67_30)
  | 2 => (baseRank_67_30, tailRank_67_30)
  | 3 => (baseRank_67_30, tailRank_67_30)
  | _ => (baseRank_92_43, tailRank_92_43)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 4)
  | 0, _ => rank_eq_92_43.symm
  | 1, _ => rank_eq_67_30.symm
  | 2, _ => rank_eq_67_30.symm
  | 3, _ => rank_eq_67_30.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (532400, 88238150, 31690120, 17320584050)
  | 1 => (222053, 28138297, 9598716, 4245307617)
  | 2 => (222053, 28138297, 9598716, 4245307617)
  | 3 => (222053, 28138297, 9598716, 4245307617)
  | _ => (532400, 88238150, 31690120, 17320584050)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 8) (b.u - 4)
  | 0, _ => groupStats_287_92_43.symm
  | 1, _ => groupStats_221_67_30.symm
  | 2, _ => groupStats_221_67_30.symm
  | 3, _ => groupStats_221_67_30.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 18 8 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 18 8 4 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨323, 109, 54, 4200000, 343011⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 298, 4, 2480191, 2985307, 221682066151, 220734573644, 0⟩, ⟨1, 285, 4, 2985308, 3491053, 0, 0, 0⟩, ⟨2, 210, 2, 3491054, 4149407, 79631606106, 79465350843, 0⟩, ⟨2, 224, 2, 4149408, 4434613, 46658788735, 46489727873, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_109_54, tailRank_109_54)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_109_54.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_323_109_54.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_101_50, tailRank_101_50)
  | 1 => (baseRank_101_50, tailRank_101_50)
  | 2 => (baseRank_67_30, tailRank_67_30)
  | _ => (baseRank_101_50, tailRank_101_50)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 4)
  | 0, _ => rank_eq_101_50.symm
  | 1, _ => rank_eq_101_50.symm
  | 2, _ => rank_eq_67_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (674934, 119046070, 44161104, 24789097060)
  | 1 => (674934, 119046070, 44161104, 24789097060)
  | 2 => (220875, 27877959, 9546543, 4187772919)
  | _ => (674934, 119046070, 44161104, 24789097060)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 8) (b.u - 4)
  | 0, _ => groupStats_304_101_50.symm
  | 1, _ => groupStats_304_101_50.symm
  | 2, _ => groupStats_220_67_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 19 8 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 19 8 4 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨323, 109, 54, 4200000, 68098⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 297, 4, 2611262, 2922968, 146787724940, 145870650970, 0⟩, ⟨1, 284, 4, 2922969, 3361947, 0, 0, 0⟩, ⟨2, 207, 2, 3361948, 3947541, 88972409025, 88806153762, 0⟩, ⟨2, 220, 2, 3947542, 4434613, 53778794494, 53611136630, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_109_54, tailRank_109_54)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_109_54.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_323_109_54.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_101_50, tailRank_101_50)
  | 1 => (baseRank_101_50, tailRank_101_50)
  | 2 => (baseRank_67_30, tailRank_67_30)
  | _ => (baseRank_101_50, tailRank_101_50)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 4)
  | 0, _ => rank_eq_101_50.symm
  | 1, _ => rank_eq_101_50.symm
  | 2, _ => rank_eq_67_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (672282, 118239862, 43982978, 24544009828)
  | 1 => (672282, 118239862, 43982978, 24544009828)
  | 2 => (219697, 27618799, 9494370, 4130757719)
  | _ => (672282, 118239862, 43982978, 24544009828)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 8) (b.u - 4)
  | 0, _ => groupStats_303_101_50.symm
  | 1, _ => groupStats_303_101_50.symm
  | 2, _ => groupStats_219_67_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 20 8 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 8 4 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨323, 109, 54, 4200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 68309⟩
  | 3 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 299, 4, 2742333, 2884012, 83266948712, 82365316454, 0⟩, ⟨1, 301, 4, 2884013, 3265968, 21014572615, 20128314182, 0⟩, ⟨2, 200, 2, 3265969, 3830970, 75522829560, 75366395283, 0⟩, ⟨3, 217, 2, 3830971, 4434613, 63023597386, 62855940713, 0⟩]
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
  | 0 => (baseRank_101_50, tailRank_101_50)
  | 1 => (baseRank_101_50, tailRank_101_50)
  | 2 => (baseRank_67_30, tailRank_67_30)
  | 3 => (baseRank_67_30, tailRank_67_30)
  | _ => (baseRank_101_50, tailRank_101_50)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 4)
  | 0, _ => rank_eq_101_50.symm
  | 1, _ => rank_eq_101_50.symm
  | 2, _ => rank_eq_67_30.symm
  | 3, _ => rank_eq_67_30.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (669630, 117436306, 43804852, 24300532360)
  | 1 => (669630, 117436306, 43804852, 24300532360)
  | 2 => (218519, 27360817, 9442197, 4074259661)
  | 3 => (218519, 27360817, 9442197, 4074259661)
  | _ => (669630, 117436306, 43804852, 24300532360)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 8) (b.u - 4)
  | 0, _ => groupStats_302_101_50.symm
  | 1, _ => groupStats_302_101_50.symm
  | 2, _ => groupStats_218_67_30.symm
  | 3, _ => groupStats_218_67_30.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 21 8 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 8 4 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨323, 109, 54, 4200000, 1572⟩
  | 2 => ⟨323, 109, 54, 4200000, 20478⟩
  | 3 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 302, 4, 2873404, 2904356, 23635360648, 22744103588, 0⟩, ⟨1, 302, 4, 2904357, 3296713, 23635360648, 22744103588, 0⟩, ⟨2, 275, 3, 3296714, 3854949, 305086470836, 304450554648, 0⟩, ⟨3, 217, 2, 3854950, 4434613, 63004397386, 62836743095, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_109_54, tailRank_109_54)
  | 2 => (baseRank_109_54, tailRank_109_54)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_109_54.symm
  | 2, _ => rank_eq_109_54.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | 2 => (830060, 155883420, 58598540, 34510707000)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_323_109_54.symm
  | 2, _ => groupStats_323_109_54.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_101_50, tailRank_101_50)
  | 1 => (baseRank_101_50, tailRank_101_50)
  | 2 => (baseRank_101_50, tailRank_101_50)
  | 3 => (baseRank_67_30, tailRank_67_30)
  | _ => (baseRank_101_50, tailRank_101_50)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 4)
  | 0, _ => rank_eq_101_50.symm
  | 1, _ => rank_eq_101_50.symm
  | 2, _ => rank_eq_101_50.symm
  | 3, _ => rank_eq_67_30.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (666978, 116635402, 43626726, 24058659352)
  | 1 => (666978, 116635402, 43626726, 24058659352)
  | 2 => (666978, 116635402, 43626726, 24058659352)
  | 3 => (217341, 27104013, 9390024, 4018276389)
  | _ => (666978, 116635402, 43626726, 24058659352)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 8) (b.u - 4)
  | 0, _ => groupStats_301_101_50.symm
  | 1, _ => groupStats_301_101_50.symm
  | 2, _ => groupStats_301_101_50.symm
  | 3, _ => groupStats_217_67_30.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 22 8 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 8 4 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 306, 4, 3004475, 3532885, 0, 0, 0⟩, ⟨1, 210, 2, 3532886, 4099553, 79599606106, 79433354813, 0⟩, ⟨1, 222, 2, 4099554, 4434613, 57791588735, 57621146710, 0⟩]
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
  | 0 => (baseRank_101_50, tailRank_101_50)
  | 1 => (baseRank_67_30, tailRank_67_30)
  | _ => (baseRank_101_50, tailRank_101_50)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 4)
  | 0, _ => rank_eq_101_50.symm
  | 1, _ => rank_eq_67_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (664326, 115837150, 43448600, 23818385500)
  | 1 => (216163, 26848387, 9337851, 3962805547)
  | _ => (664326, 115837150, 43448600, 23818385500)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 8) (b.u - 4)
  | 0, _ => groupStats_300_101_50.symm
  | 1, _ => groupStats_216_67_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 23 8 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 8 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 13774⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 13774⟩
private def bonds : List AQInterval := [⟨0, 309, 4, 3135546, 3715668, 0, 0, 0⟩, ⟨1, 214, 2, 3715669, 4355928, 72204400286, 72036755920, 0⟩, ⟨1, 225, 2, 4355929, 4434613, 33180391610, 33014144287, 0⟩]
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
  | 0 => (baseRank_101_50, tailRank_101_50)
  | 1 => (baseRank_67_30, tailRank_67_30)
  | _ => (baseRank_101_50, tailRank_101_50)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 4)
  | 0, _ => rank_eq_101_50.symm
  | 1, _ => rank_eq_67_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (661674, 115041550, 43270474, 23579705500)
  | 1 => (214985, 26593939, 9285678, 3907844779)
  | _ => (661674, 115041550, 43270474, 23579705500)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 8) (b.u - 4)
  | 0, _ => groupStats_299_101_50.symm
  | 1, _ => groupStats_215_67_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 24 8 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 8 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 268, 3, 3266617, 3877091, 24078974801, 23667190918, 0⟩, ⟨1, 217, 2, 3877092, 4434613, 62857197386, 62689561357, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_88_43, tailRank_88_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_88_43, tailRank_88_43)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_88_43.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_284_88_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_80_39, tailRank_80_39)
  | 1 => (baseRank_67_30, tailRank_67_30)
  | _ => (baseRank_80_39, tailRank_80_39)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 4)
  | 0, _ => rank_eq_80_39.symm
  | 1, _ => rank_eq_67_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (369600, 55019860, 19175320, 9732749740)
  | 1 => (213807, 26340669, 9233505, 3853391729)
  | _ => (369600, 55019860, 19175320, 9732749740)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 8) (b.u - 4)
  | 0, _ => groupStats_259_80_39.symm
  | 1, _ => groupStats_214_67_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 25 8 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 8 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p25

namespace p26
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 271, 3, 3397688, 4005529, 16654536648, 16070279688, 0⟩, ⟨1, 220, 2, 4005530, 4434613, 53513194494, 53345569581, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_88_43, tailRank_88_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_88_43, tailRank_88_43)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_88_43.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_284_88_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_80_39, tailRank_80_39)
  | 1 => (baseRank_67_30, tailRank_67_30)
  | _ => (baseRank_80_39, tailRank_80_39)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 4)
  | 0, _ => rank_eq_80_39.symm
  | 1, _ => rank_eq_67_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (367920, 54584740, 19086020, 9620053660)
  | 1 => (212629, 26088577, 9181332, 3799444041)
  | _ => (367920, 54584740, 19086020, 9620053660)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 26) (b.w - 8) (b.u - 4)
  | 0, _ => groupStats_258_80_39.symm
  | 1, _ => groupStats_213_67_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 26 8 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 26 8 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p26

namespace p27
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 284, 3, 3528759, 3955726, 138824233195, 138264388559, 0⟩, ⟨1, 216, 2, 3955727, 4434613, 45641206106, 45479167777, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_100_47, tailRank_100_47)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_100_47, tailRank_100_47)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_100_47.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_305_100_47.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_92_43, tailRank_92_43)
  | 1 => (baseRank_67_30, tailRank_67_30)
  | _ => (baseRank_92_43, tailRank_92_43)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 4)
  | 0, _ => rank_eq_92_43.symm
  | 1, _ => rank_eq_67_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (512600, 82634750, 30481330, 15734689850)
  | 1 => (211451, 25837663, 9129159, 3745999359)
  | _ => (512600, 82634750, 30481330, 15734689850)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 27) (b.w - 8) (b.u - 4)
  | 0, _ => groupStats_278_92_43.symm
  | 1, _ => groupStats_212_67_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 27 8 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 27 8 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p27

namespace p28
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 289, 3, 3659830, 4298908, 116747418172, 116184348308, 0⟩, ⟨1, 223, 2, 4298909, 4434613, 28930797386, 28767370351, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_100_47, tailRank_100_47)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_100_47, tailRank_100_47)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_100_47.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_305_100_47.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_92_43, tailRank_92_43)
  | 1 => (baseRank_67_30, tailRank_67_30)
  | _ => (baseRank_92_43, tailRank_92_43)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 4)
  | 0, _ => rank_eq_92_43.symm
  | 1, _ => rank_eq_67_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (510400, 82023150, 30347020, 15564665050)
  | 1 => (210273, 25587927, 9076986, 3693055327)
  | _ => (510400, 82023150, 30347020, 15564665050)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 28) (b.w - 8) (b.u - 4)
  | 0, _ => groupStats_277_92_43.symm
  | 1, _ => groupStats_211_67_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 28 8 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 28 8 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p28

namespace p29
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 293, 3, 3790901, 4434613, 91595410696, 91032493280, 0⟩]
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
  | 0 => (baseRank_92_43, tailRank_92_43)
  | _ => (baseRank_92_43, tailRank_92_43)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 4)
  | 0, _ => rank_eq_92_43.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (508200, 81413750, 30212710, 15395861250)
  | _ => (508200, 81413750, 30212710, 15395861250)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 29) (b.w - 8) (b.u - 4)
  | 0, _ => groupStats_276_92_43.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 1481 2030 4434613 (323, 109, 54, 4200000) 29 8 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 29 8 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p29

namespace p30
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 296, 3, 3921972, 4434613, 210933320134, 209924780217, 0⟩]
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
  | 0 => (baseRank_101_50, tailRank_101_50)
  | _ => (baseRank_101_50, tailRank_101_50)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 4)
  | 0, _ => rank_eq_101_50.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (645762, 110323642, 42201718, 22180799368)
  | _ => (645762, 110323642, 42201718, 22180799368)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 30) (b.w - 8) (b.u - 4)
  | 0, _ => groupStats_293_101_50.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 1481 2030 4434613 (323, 109, 54, 4200000) 30 8 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 30 8 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p30

namespace p31
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 299, 3, 4053043, 4434613, 193454561040, 192785607703, 0⟩]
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
  | 0 => (baseRank_101_50, tailRank_101_50)
  | _ => (baseRank_101_50, tailRank_101_50)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 4)
  | 0, _ => rank_eq_101_50.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (643110, 109546606, 42023592, 21953127820)
  | _ => (643110, 109546606, 42023592, 21953127820)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 31) (b.w - 8) (b.u - 4)
  | 0, _ => groupStats_292_101_50.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 1481 2030 4434613 (323, 109, 54, 4200000) 31 8 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 31 8 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 303, 3, 4184114, 4434613, 154323151990, 153654304652, 0⟩]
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
  | 0 => (baseRank_101_50, tailRank_101_50)
  | _ => (baseRank_101_50, tailRank_101_50)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 4)
  | 0, _ => rank_eq_101_50.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (640458, 108772222, 41845466, 21727007692)
  | _ => (640458, 108772222, 41845466, 21727007692)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 32) (b.w - 8) (b.u - 4)
  | 0, _ => groupStats_291_101_50.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 1481 2030 4434613 (323, 109, 54, 4200000) 32 8 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 32 8 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p32

namespace p33
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 306, 3, 4315185, 4434613, 109769551990, 109104916028, 0⟩]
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
  | 0 => (baseRank_101_50, tailRank_101_50)
  | _ => (baseRank_101_50, tailRank_101_50)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 4)
  | 0, _ => rank_eq_101_50.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (637806, 108000490, 41667340, 21502433680)
  | _ => (637806, 108000490, 41667340, 21502433680)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 33) (b.w - 8) (b.u - 4)
  | 0, _ => groupStats_290_101_50.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 1481 2030 4434613 (323, 109, 54, 4200000) 33 8 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 33 8 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p33

theorem choose (d : Nat) (hd : 8 - 4 ≤ d) (hdHi : d ≤ 33)
    (hLive : lamStartExact d 8 1481 2030 ≤ 4434613) : HasBook d 8 4 := by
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
  | 26 => exact p26.offer
  | 27 => exact p27.offer
  | 28 => exact p28.offer
  | 29 => exact p29.offer
  | 30 => exact p30.offer
  | 31 => exact p31.offer
  | 32 => exact p32.offer
  | 33 => exact p33.offer
  | _ + 34 => omega

end R8H4

end Koala7000.Anchor25QCert.UpperLow7040

end BundlePiece6
