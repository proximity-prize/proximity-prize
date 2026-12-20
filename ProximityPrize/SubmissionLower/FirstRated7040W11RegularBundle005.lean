import ProximityPrize.SubmissionLower.FirstRated7040W11RegularBundle004
import ProximityPrize.SubmissionLower.FirstRated7040RegularHighCacheBundle003
import ProximityPrize.SubmissionLower.FirstRated7040RegularTailCacheBundle002
import ProximityPrize.SubmissionLower.FirstRated7040RegularTailCacheBundle004
import ProximityPrize.SubmissionLower.FirstRated7040RegularTailCacheBundle005
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle000
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle001
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle002
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle003
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle004
import ProximityPrize.SubmissionLower.FirstRated7040W11RegularCacheBundle003
import ProximityPrize.SubmissionLower.FirstRated7040W11RegularCacheBundle004
import ProximityPrize.SubmissionLower.FirstRated7040W11RegularCacheBundle006
import ProximityPrize.SubmissionLower.FirstRated7040W11RegularCacheBundle007
import ProximityPrize.SubmissionLower.FirstRated7040W11RegularCacheBundle008
import ProximityPrize.SubmissionLower.FirstRated7040W11RegularCore
import ProximityPrize.SubmissionLower.FirstRated7040RegularTailCacheBundle001
import ProximityPrize.SubmissionLower.FirstRated7040W11RegularCacheBundle001
import ProximityPrize.SubmissionLower.FirstRated7040RegularHighCacheBundle002
import ProximityPrize.SubmissionLower.FirstRated7040RegularTailCacheBundle000
import ProximityPrize.SubmissionLower.FirstRated7040W11RegularCacheBundle000
import ProximityPrize.SubmissionLower.FirstRated7040W11RegularCacheBundle002

section BundlePiece0

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.W11Regular7040

namespace R6H3

namespace p3
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 241113⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 250, 7, 384507, 1235642, 1063188251, 0, 0⟩, ⟨1, 184, 3, 1235643, 2580266, 181548237726, 181302491550, 0⟩, ⟨2, 245, 3, 2580267, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_300_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_87_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_87_40)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_87_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_87_40)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_87_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (500856, 84944128, 28229484, 17192593304)
  | 1 => (252720, 34048144, 11266688, 5477474912)
  | 2 => (252720, 34048144, 11266688, 5477474912)
  | _ => (500856, 84944128, 28229484, 17192593304)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 3) (b.w - 6) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_297_87_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_236_69_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_236_69_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 3 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 3 6 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p3

namespace p4
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 240933⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 250, 7, 515578, 1144100, 0, 0, 0⟩, ⟨1, 204, 5, 1144101, 1952976, 0, 0, 0⟩, ⟨2, 197, 2, 1952977, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_300_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_87_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_87_40)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_87_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_87_40)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_87_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (498888, 84359632, 28115996, 17018997992)
  | 1 => (251472, 33753616, 11209744, 5407966304)
  | 2 => (251472, 33753616, 11209744, 5407966304)
  | _ => (498888, 84359632, 28115996, 17018997992)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 4) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_296_87_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_235_69_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_235_69_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 4 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 4 6 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p4

namespace p5
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 71617⟩
  | 2 => ⟨239, 75, 34, 3200000, 241119⟩
  | 3 => ⟨239, 75, 34, 3200000, 240991⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 195, 5, 646649, 877294, 41499311625, 40903278057, 0⟩, ⟨1, 195, 5, 877295, 1611181, 24683804361, 24285473220, 0⟩, ⟨2, 181, 2, 1611182, 4108714, 260850826620, 260670232908, 0⟩, ⟨3, 261, 4, 4108715, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (250224, 33460336, 11152800, 5339045504)
  | 1 => (250224, 33460336, 11152800, 5339045504)
  | 2 => (250224, 33460336, 11152800, 5339045504)
  | 3 => (250224, 33460336, 11152800, 5339045504)
  | _ => (250224, 33460336, 11152800, 5339045504)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 5) (b.w - 6) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_234_69_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_234_69_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_234_69_31.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_234_69_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2601 2900 5601749 (384, 128, 62, 4200000) 5 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 5 6 3 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p5

namespace p6
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 31990⟩
  | 1 => ⟨239, 75, 34, 3200000, 241110⟩
  | 2 => ⟨239, 75, 34, 3200000, 240814⟩
  | _ => ⟨239, 75, 34, 3200000, 31990⟩
private def bonds : List AQInterval := [⟨0, 197, 5, 777720, 1524431, 17537711625, 16944650793, 0⟩, ⟨1, 206, 5, 1524432, 2518465, 0, 0, 0⟩, ⟨2, 220, 3, 2518466, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (248976, 33168304, 11095856, 5270710016)
  | 1 => (248976, 33168304, 11095856, 5270710016)
  | 2 => (248976, 33168304, 11095856, 5270710016)
  | _ => (248976, 33168304, 11095856, 5270710016)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 6) (b.w - 6) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_233_69_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_233_69_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_233_69_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 6 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 6 6 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p6

namespace p7
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 241007⟩
  | 2 => ⟨239, 75, 34, 3200000, 240861⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 260, 6, 908791, 1725542, 54926334430, 53559164271, 0⟩, ⟨1, 207, 4, 1725543, 2773503, 22469623902, 22158725262, 0⟩, ⟨2, 222, 3, 2773504, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_300_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_87_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_87_40)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_87_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_87_40)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_87_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (492984, 82617952, 27775532, 16505198456)
  | 1 => (247728, 32877520, 11038912, 5202957344)
  | 2 => (247728, 32877520, 11038912, 5202957344)
  | _ => (492984, 82617952, 27775532, 16505198456)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 7) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_293_87_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_232_69_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_232_69_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 7 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 7 6 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p7

namespace p8
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 240971⟩
  | 2 => ⟨239, 75, 34, 3200000, 240663⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 266, 6, 1039862, 1871484, 19554809430, 18192027550, 0⟩, ⟨1, 212, 4, 1871485, 2975800, 3759218055, 3448319415, 0⟩, ⟨2, 235, 3, 2975801, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_300_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_87_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_87_40)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_87_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_87_40)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_87_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (491016, 82041328, 27662044, 16336247624)
  | 1 => (246480, 32587984, 10981968, 5135784992)
  | 2 => (246480, 32587984, 10981968, 5135784992)
  | _ => (491016, 82041328, 27662044, 16336247624)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 8) (b.w - 6) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_292_87_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_231_69_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_231_69_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 8 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 8 6 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p8

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 6706⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 128, 62, 4200000, 6706⟩
private def bonds : List AQInterval := [⟨0, 339, 8, 1170933, 1802621, 196851560472, 192529659672, 0⟩, ⟨1, 214, 4, 1802622, 2774360, 6360806392, 6044954780, 0⟩, ⟨1, 204, 2, 2774361, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_59, tailRank_122_59)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | _ => (baseRank_122_59, tailRank_122_59)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => rank_eq_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1209600, 262461760, 95669870, 67337853760)
  | 1 => (245232, 32299696, 10925024, 5069190464)
  | _ => (1209600, 262461760, 95669870, 67337853760)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_375_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_230_69_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 9 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 9 6 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 31883⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 128, 62, 4200000, 31883⟩
private def bonds : List AQInterval := [⟨0, 343, 8, 1302004, 1913834, 51699560472, 47391379992, 0⟩, ⟨1, 220, 4, 1913835, 2855618, 14655171750, 14324538240, 0⟩, ⟨1, 208, 2, 2855619, 5601749, 211490788735, 211301278403, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_59, tailRank_122_59)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | _ => (baseRank_122_59, tailRank_122_59)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => rank_eq_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1205760, 261021760, 95358340, 66797853760)
  | 1 => (243984, 32012656, 10868080, 5003171264)
  | _ => (1205760, 261021760, 95358340, 66797853760)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_374_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_229_69_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 10 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 6 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 240937⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 279, 6, 1433075, 2110866, 4722063798, 3140896609, 0⟩, ⟨1, 219, 4, 2110867, 3097709, 0, 0, 0⟩, ⟨2, 209, 2, 3097710, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_94_44, Koala7000.Anchor25QCert.UpperLow7040.tailRank_94_44)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_94_44, Koala7000.Anchor25QCert.UpperLow7040.tailRank_94_44)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_94_44.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (569160, 96599610, 34623060, 19421588970)
  | 1 => (242736, 31726864, 10811136, 4937724896)
  | 2 => (242736, 31726864, 10811136, 4937724896)
  | _ => (569160, 96599610, 34623060, 19421588970)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_294_94_44.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_228_69_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_228_69_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 11 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 6 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 6686⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 241005⟩
  | _ => ⟨360, 122, 59, 4100000, 6686⟩
private def bonds : List AQInterval := [⟨0, 330, 7, 1564146, 2440682, 124861536000, 121648036968, 0⟩, ⟨1, 213, 3, 2440683, 3845875, 85138602610, 84890876198, 0⟩, ⟨2, 233, 3, 3845876, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_59, tailRank_122_59)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_122_59, tailRank_122_59)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1152000, 241264960, 90996920, 59536356160)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1152000, 241264960, 90996920, 59536356160)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_360_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_116_56, tailRank_116_56)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | _ => (baseRank_116_56, tailRank_116_56)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => rank_eq_116_56.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1011807, 204387332, 76017328, 48719448158)
  | 1 => (241488, 31442320, 10754192, 4872848864)
  | 2 => (241488, 31442320, 10754192, 4872848864)
  | _ => (1011807, 204387332, 76017328, 48719448158)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_348_116_56.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_227_69_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_227_69_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 12 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 6 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 4643⟩
  | 1 => ⟨239, 75, 34, 3200000, 47840⟩
  | 2 => ⟨239, 75, 34, 3200000, 240971⟩
  | _ => ⟨384, 128, 62, 4200000, 4643⟩
private def bonds : List AQInterval := [⟨0, 347, 7, 1695217, 2433593, 234714795227, 232149913604, 0⟩, ⟨1, 227, 4, 2433594, 3629228, 0, 0, 0⟩, ⟨2, 231, 3, 3629229, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_59, tailRank_122_59)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | _ => (baseRank_122_59, tailRank_122_59)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => rank_eq_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1194240, 256724800, 94423750, 65195080000)
  | 1 => (240240, 31159024, 10697248, 4808540672)
  | 2 => (240240, 31159024, 10697248, 4808540672)
  | _ => (1194240, 256724800, 94423750, 65195080000)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_371_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_226_69_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_226_69_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 13 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 6 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 107340⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 219, 4, 1826288, 2651510, 11617879496, 11143730105, 0⟩, ⟨1, 222, 4, 2651511, 3930648, 0, 0, 0⟩, ⟨0, 245, 3, 3930649, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (238992, 30876976, 10640304, 4744797824)
  | 1 => (238992, 30876976, 10640304, 4744797824)
  | _ => (238992, 30876976, 10640304, 4744797824)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 6) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_225_69_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_225_69_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 14 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 6 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 31903⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 128, 62, 4200000, 31903⟩
private def bonds : List AQInterval := [⟨0, 354, 7, 1957359, 2798059, 33141115413, 29372600853, 0⟩, ⟨1, 218, 3, 2798060, 4090932, 44447776977, 44087731639, 0⟩, ⟨1, 246, 3, 4090933, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_59, tailRank_122_59)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | _ => (baseRank_122_59, tailRank_122_59)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => rank_eq_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1186560, 253879360, 93800690, 64140842560)
  | 1 => (237744, 30596176, 10583360, 4681617824)
  | _ => (1186560, 253879360, 93800690, 64140842560)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_369_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_224_69_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 15 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 6 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 47875⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨360, 122, 59, 4100000, 1500⟩
private def bonds : List AQInterval := [⟨0, 335, 6, 2088430, 2454280, 246167473894, 244267373138, 0⟩, ⟨1, 205, 3, 2454281, 3394379, 69727437726, 69495564318, 0⟩, ⟨2, 174, 1, 3394380, 5601749, 265257425805, 265155361869, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_59, tailRank_122_59)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_122_59, tailRank_122_59)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1152000, 241264960, 90996920, 59536356160)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1152000, 241264960, 90996920, 59536356160)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_360_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_116_56, tailRank_116_56)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | _ => (baseRank_116_56, tailRank_116_56)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => rank_eq_116_56.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (997899, 199568210, 74944664, 47049605000)
  | 1 => (236496, 30316624, 10526416, 4618998176)
  | 2 => (236496, 30316624, 10526416, 4618998176)
  | _ => (997899, 199568210, 74944664, 47049605000)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_344_116_56.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_223_69_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_223_69_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 16 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 16 6 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 31920⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨360, 122, 59, 4100000, 31920⟩
private def bonds : List AQInterval := [⟨0, 335, 6, 2219501, 3058210, 115135707891, 113301491667, 0⟩, ⟨1, 228, 3, 3058211, 4405007, 27279389579, 27033668017, 0⟩, ⟨1, 250, 3, 4405008, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_59, tailRank_122_59)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_122_59, tailRank_122_59)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1152000, 241264960, 90996920, 59536356160)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1152000, 241264960, 90996920, 59536356160)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_360_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_116_56, tailRank_116_56)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | _ => (baseRank_116_56, tailRank_116_56)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => rank_eq_116_56.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (994422, 198372122, 74676498, 46638150728)
  | 1 => (235248, 30038320, 10469472, 4556936384)
  | _ => (994422, 198372122, 74676498, 46638150728)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_343_116_56.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_222_69_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 17 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 6 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 31890⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 128, 62, 4200000, 31890⟩
private def bonds : List AQInterval := [⟨0, 361, 6, 2350572, 3149938, 228125922497, 225929789957, 0⟩, ⟨1, 225, 3, 3149939, 4483646, 6735546843, 6380180179, 0⟩, ⟨1, 251, 3, 4483647, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_59, tailRank_122_59)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | _ => (baseRank_122_59, tailRank_122_59)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => rank_eq_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1175040, 249640000, 92866100, 62580750400)
  | 1 => (234000, 29761264, 10412528, 4495429952)
  | _ => (1175040, 249640000, 92866100, 62580750400)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_366_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_221_69_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 18 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 18 6 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 1500⟩
  | 1 => ⟨360, 122, 59, 4100000, 6693⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨384, 128, 62, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 360, 6, 2481643, 2632905, 218965747196, 216780286016, 0⟩, ⟨1, 329, 5, 2632906, 3605573, 352317439039, 350790222518, 0⟩, ⟨2, 210, 2, 3605574, 5601749, 130038011949, 129867822813, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | 1 => (baseRank_122_59, tailRank_122_59)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | 1, _ => rank_eq_122_59.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | 1 => (1152000, 241264960, 90996920, 59536356160)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | 1, _ => groupStats_360_122_59.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_59, tailRank_122_59)
  | 1 => (baseRank_116_56, tailRank_116_56)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | _ => (baseRank_122_59, tailRank_122_59)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => rank_eq_122_59.symm
  | 1, _ => rank_eq_116_56.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1171200, 248234560, 92554570, 62066359360)
  | 1 => (987468, 195990377, 74140166, 45822401327)
  | 2 => (232752, 29485456, 10355584, 4434476384)
  | _ => (1171200, 248234560, 92554570, 62066359360)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_365_122_59.symm
  | 1, _ => groupStats_341_116_56.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_220_69_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 19 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 19 6 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨274, 91, 43, 3200000, 1715⟩
  | 1 => ⟨239, 75, 34, 3200000, 1715⟩
  | _ => ⟨274, 91, 43, 3200000, 1715⟩
private def bonds : List AQInterval := [⟨0, 261, 4, 2612714, 3666537, 46690140093, 45898601776, 0⟩, ⟨1, 204, 2, 3666538, 5601749, 106425138866, 106175581474, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_91_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_91_43)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_91_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_91_43)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_91_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (494802, 78655192, 29116274, 14764067010)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (494802, 78655192, 29116274, 14764067010)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_274_91_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_85_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_85_40)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_85_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_85_40)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_85_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (400775, 59116670, 22012490, 10291298480)
  | 1 => (231504, 29210896, 10298640, 4374073184)
  | _ => (400775, 59116670, 22012490, 10291298480)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_254_85_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_219_69_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 20 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 6 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 241150⟩
  | 2 => ⟨239, 75, 34, 3200000, 241344⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 272, 4, 2743785, 3671694, 18730923236, 17952603768, 0⟩, ⟨1, 223, 3, 3671695, 5486999, 0, 0, 0⟩, ⟨2, 244, 3, 5487000, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_284_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_82_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_82_40)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_82_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_82_40)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_82_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (393149, 59499487, 20903727, 10691531911)
  | 1 => (230256, 28937584, 10241696, 4314217856)
  | 2 => (230256, 28937584, 10241696, 4314217856)
  | _ => (393149, 59499487, 20903727, 10691531911)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 6) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_263_82_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_218_69_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_218_69_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 21 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 6 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 47647⟩
  | 1 => ⟨239, 75, 34, 3200000, 241137⟩
  | _ => ⟨360, 122, 59, 4100000, 47647⟩
private def bonds : List AQInterval := [⟨0, 339, 5, 2874856, 3812688, 179760739039, 178250231057, 0⟩, ⟨1, 226, 3, 3812689, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_59, tailRank_122_59)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_122_59, tailRank_122_59)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1152000, 241264960, 90996920, 59536356160)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1152000, 241264960, 90996920, 59536356160)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_360_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_116_56, tailRank_116_56)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | _ => (baseRank_116_56, tailRank_116_56)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => rank_eq_116_56.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (977037, 192443837, 73335668, 44616570773)
  | 1 => (229008, 28665520, 10184752, 4254907904)
  | _ => (977037, 192443837, 73335668, 44616570773)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_338_116_56.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_217_69_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 22 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 6 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 106602⟩
  | 1 => ⟨239, 75, 34, 3200000, 240930⟩
  | _ => ⟨360, 122, 59, 4100000, 106602⟩
private def bonds : List AQInterval := [⟨0, 343, 5, 3005927, 3927320, 203659563860, 202116895702, 0⟩, ⟨1, 238, 3, 3927321, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_59, tailRank_122_59)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_122_59, tailRank_122_59)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1152000, 241264960, 90996920, 59536356160)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1152000, 241264960, 90996920, 59536356160)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_360_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_116_56, tailRank_116_56)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | _ => (baseRank_116_56, tailRank_116_56)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => rank_eq_116_56.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (973560, 191268611, 73067502, 44219344385)
  | 1 => (227760, 28394704, 10127808, 4196140832)
  | _ => (973560, 191268611, 73067502, 44219344385)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_337_116_56.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_216_69_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 23 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 6 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 14473⟩
  | 1 => ⟨239, 75, 34, 3200000, 31995⟩
  | _ => ⟨384, 128, 62, 4200000, 14473⟩
private def bonds : List AQInterval := [⟨0, 356, 5, 3136998, 4088043, 261760674249, 260018608077, 0⟩, ⟨1, 242, 3, 4088044, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_59, tailRank_122_59)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | _ => (baseRank_122_59, tailRank_122_59)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => rank_eq_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1152000, 241264960, 90996920, 59536356160)
  | 1 => (226512, 28125136, 10070864, 4137914144)
  | _ => (1152000, 241264960, 90996920, 59536356160)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_360_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_215_69_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 24 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 6 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 241135⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 226, 3, 3268069, 4164173, 853811349, 620010903, 0⟩, ⟨1, 232, 3, 4164174, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (225264, 27856816, 10013920, 4080225344)
  | 1 => (225264, 27856816, 10013920, 4080225344)
  | _ => (225264, 27856816, 10013920, 4080225344)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 6) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_214_69_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_214_69_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 25 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 6 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p25

namespace p26
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 9699⟩
  | 1 => ⟨239, 75, 34, 3200000, 107371⟩
  | _ => ⟨239, 75, 34, 3200000, 9699⟩
private def bonds : List AQInterval := [⟨0, 232, 3, 3399140, 4574970, 9723906975, 9368169567, 0⟩, ⟨1, 236, 3, 4574971, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (224016, 27589744, 9956976, 4023071936)
  | 1 => (224016, 27589744, 9956976, 4023071936)
  | _ => (224016, 27589744, 9956976, 4023071936)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 26) (b.w - 6) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_213_69_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_213_69_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 26 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 26 6 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p26

namespace p27
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 106542⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 128, 62, 4200000, 106542⟩
private def bonds : List AQInterval := [⟨0, 367, 5, 3530211, 4659204, 75053853320, 73321126573, 0⟩, ⟨1, 228, 2, 4659205, 5601749, 74002794494, 73832627590, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_59, tailRank_122_59)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | _ => (baseRank_122_59, tailRank_122_59)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => rank_eq_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1140480, 237129280, 90062330, 58051639360)
  | 1 => (222768, 27323920, 9900032, 3966451424)
  | _ => (1140480, 237129280, 90062330, 58051639360)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 27) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_357_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_212_69_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 27 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 27 6 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p27

namespace p28
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 71227⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 128, 62, 4200000, 71227⟩
private def bonds : List AQInterval := [⟨0, 366, 5, 3661282, 4491401, 0, 0, 0⟩, ⟨1, 223, 2, 4491402, 5601749, 77945203193, 77778000688, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_59, tailRank_122_59)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | _ => (baseRank_122_59, tailRank_122_59)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => rank_eq_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1136640, 235758400, 89750800, 57562235200)
  | 1 => (221520, 27059344, 9843088, 3910361312)
  | _ => (1136640, 235758400, 89750800, 57562235200)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 28) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_356_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_211_69_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 28 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 28 6 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p28

namespace p29
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 1500⟩
  | 1 => ⟨384, 128, 62, 4200000, 159792⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 128, 62, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 373, 5, 3792353, 4012517, 0, 0, 0⟩, ⟨1, 341, 4, 4012518, 5335481, 251366834250, 250086271050, 0⟩, ⟨2, 238, 2, 5335482, 5601749, 48901983015, 48730373016, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | 1 => (baseRank_128_62, tailRank_128_62)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | 1, _ => rank_eq_128_62.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | 1 => (1354941, 302019585, 112370853, 79431072063)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | 1, _ => groupStats_384_128_62.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_59, tailRank_122_59)
  | 1 => (baseRank_122_59, tailRank_122_59)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | _ => (baseRank_122_59, tailRank_122_59)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => rank_eq_122_59.symm
  | 1, _ => rank_eq_122_59.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1132800, 234391360, 89439270, 57075568960)
  | 1 => (1132800, 234391360, 89439270, 57075568960)
  | 2 => (220272, 26796016, 9786144, 3854799104)
  | _ => (1132800, 234391360, 89439270, 57075568960)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 29) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_355_122_59.symm
  | 1, _ => groupStats_355_122_59.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_210_69_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 29 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 29 6 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p29

namespace p30
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 1500⟩
  | 1 => ⟨210, 71, 31, 3200000, 881⟩
  | 2 => ⟨239, 75, 34, 3200000, 241230⟩
  | _ => ⟨384, 128, 62, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 377, 5, 3923424, 3951818, 0, 0, 0⟩, ⟨1, 194, 2, 3951819, 4957361, 41412024131, 41224063131, 0⟩, ⟨2, 213, 2, 4957362, 5601749, 17778844260, 17635409748, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_31)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | 1 => (230256, 28116160, 10490000, 4050029200)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_210_71_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_59, tailRank_122_59)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_28, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_28)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | _ => (baseRank_122_59, tailRank_122_59)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => rank_eq_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_28.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1128960, 233028160, 89127740, 56591632960)
  | 1 => (163647, 17282666, 6797020, 2141430644)
  | 2 => (219024, 26533936, 9729200, 3799762304)
  | _ => (1128960, 233028160, 89127740, 56591632960)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 30) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_354_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_180_65_28.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_209_69_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 30 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 30 6 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p30

namespace p31
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | 1 => ⟨239, 75, 34, 3200000, 241275⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 198, 2, 4054495, 5242250, 39082910417, 38895238372, 0⟩, ⟨1, 214, 2, 5242251, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_31)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_31)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (230256, 28116160, 10490000, 4050029200)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (230256, 28116160, 10490000, 4050029200)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_210_71_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_28, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_28)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_28, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_28)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_28.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (162545, 17084306, 6749837, 2105725844)
  | 1 => (217776, 26273104, 9672256, 3745248416)
  | _ => (162545, 17084306, 6749837, 2105725844)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 31) (b.w - 6) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_179_65_28.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_208_69_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 31 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 31 6 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | 1 => ⟨239, 75, 34, 3200000, 241346⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 202, 2, 4185566, 5552275, 31332356401, 31145645909, 0⟩, ⟨1, 214, 2, 5552276, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_31)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_31)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (230256, 28116160, 10490000, 4050029200)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (230256, 28116160, 10490000, 4050029200)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_210_71_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_28, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_28)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_28, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_28)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_28.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (161443, 16887048, 6702654, 2070416662)
  | 1 => (216528, 26013520, 9615312, 3691254944)
  | _ => (161443, 16887048, 6702654, 2070416662)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 32) (b.w - 6) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_178_65_28.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_207_69_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 32 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 32 6 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p32

namespace p33
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 31959⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 128, 62, 4200000, 31959⟩
private def bonds : List AQInterval := [⟨0, 353, 4, 4316637, 5505103, 128953566714, 127657762684, 0⟩, ⟨1, 235, 2, 5505104, 5601749, 23263597386, 23100873438, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_59, tailRank_122_59)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | _ => (baseRank_122_59, tailRank_122_59)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => rank_eq_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1117440, 228961600, 88193150, 55156129600)
  | 1 => (215280, 25755184, 9558368, 3637779392)
  | _ => (1117440, 228961600, 88193150, 55156129600)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 33) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_351_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_206_69_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 33 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 33 6 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p33

namespace p34
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 106641⟩
  | _ => ⟨384, 128, 62, 4200000, 106641⟩
private def bonds : List AQInterval := [⟨0, 357, 4, 4447708, 5601749, 167366699199, 166040460752, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_59, tailRank_122_59)
  | _ => (baseRank_122_59, tailRank_122_59)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => rank_eq_122_59.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1113600, 227613760, 87881620, 54683037760)
  | _ => (1113600, 227613760, 87881620, 54683037760)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 34) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_350_122_59.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 34 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 34 6 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p34

namespace p35
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 159691⟩
  | _ => ⟨384, 128, 62, 4200000, 159691⟩
private def bonds : List AQInterval := [⟨0, 361, 4, 4578779, 5601749, 86726699199, 85408083152, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_59, tailRank_122_59)
  | _ => (baseRank_122_59, tailRank_122_59)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => rank_eq_122_59.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1109760, 226269760, 87570090, 54212637760)
  | _ => (1109760, 226269760, 87570090, 54212637760)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 35) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_349_122_59.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 35 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 35 6 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p35

namespace p36
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 9833⟩
  | _ => ⟨384, 128, 62, 4200000, 9833⟩
private def bonds : List AQInterval := [⟨0, 356, 4, 4709850, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_59, tailRank_122_59)
  | _ => (baseRank_122_59, tailRank_122_59)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => rank_eq_122_59.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1105920, 224929600, 87258560, 53744921920)
  | _ => (1105920, 224929600, 87258560, 53744921920)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 36) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_348_122_59.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 36 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 36 6 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p36

namespace p37
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 224, 2, 4840921, 5601749, 45644411949, 45484692894, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (210288, 24734320, 9330592, 3429006464)
  | _ => (210288, 24734320, 9330592, 3429006464)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 37) (b.w - 6) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_202_69_31.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 37 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 37 6 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p37

namespace p38
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 227, 2, 4971992, 5601749, 52639603193, 52475540164, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (209040, 24482224, 9273648, 3378083072)
  | _ => (209040, 24482224, 9273648, 3378083072)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 38) (b.w - 6) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_201_69_31.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 38 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 38 6 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p38

namespace p39
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1136⟩
  | _ => ⟨239, 75, 34, 3200000, 1136⟩
private def bonds : List AQInterval := [⟨0, 233, 2, 5103063, 5601749, 49871591610, 49703273535, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (207792, 24231376, 9216704, 3327662624)
  | _ => (207792, 24231376, 9216704, 3327662624)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 39) (b.w - 6) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_200_69_31.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 39 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 39 6 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p39

namespace p40
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 233, 2, 5234134, 5601749, 33337197386, 33173223682, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (206544, 23981776, 9159760, 3277742624)
  | _ => (206544, 23981776, 9159760, 3277742624)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 40) (b.w - 6) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_199_69_31.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 40 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 40 6 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p40

namespace p41
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 237, 2, 5365205, 5601749, 41657185870, 41487608114, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (205296, 23733424, 9102816, 3228320576)
  | _ => (205296, 23733424, 9102816, 3228320576)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 41) (b.w - 6) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_198_69_31.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 41 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 41 6 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p41

theorem choose (d : Nat) (hd : 6 - 3 ≤ d) (hdHi : d ≤ 41)
    (hLive : lamStartExact d 6 2601 2900 ≤ 5601749) (hReg : Regular d 6 3) : HasBook d 6 3 := by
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
  | 26 => exact p26.offer
  | 27 => exact p27.offer
  | 28 => exact p28.offer
  | 29 => exact p29.offer
  | 30 => exact p30.offer
  | 31 => exact p31.offer
  | 32 => exact p32.offer
  | 33 => exact p33.offer
  | 34 => exact p34.offer
  | 35 => exact p35.offer
  | 36 => exact p36.offer
  | 37 => exact p37.offer
  | 38 => exact p38.offer
  | 39 => exact p39.offer
  | 40 => exact p40.offer
  | 41 => exact p41.offer
  | _ + 42 => omega

end R6H3

end Koala7000.Anchor25QCert.W11Regular7040

end BundlePiece0

section BundlePiece1

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.W11Regular7040

namespace R7H1

namespace p6
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 241171⟩
  | _ => ⟨384, 128, 62, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 322, 8, 774819, 1252802, 0, 0, 0⟩, ⟨1, 200, 4, 1252803, 2194986, 8634344516, 8160565270, 0⟩, ⟨2, 185, 2, 2194987, 5601749, 182361238380, 182195051004, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_121_61, tailRank_121_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | _ => (baseRank_121_61, tailRank_121_61)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => rank_eq_121_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1204567, 262909512, 94584038, 67943928778)
  | 1 => (244800, 32555850, 10803500, 5170494750)
  | 2 => (244800, 32555850, 10803500, 5170494750)
  | _ => (1204567, 262909512, 94584038, 67943928778)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 6) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_378_121_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_233_68_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_233_68_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 6 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 6 7 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p6

namespace p7
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 6572⟩
  | 2 => ⟨239, 75, 34, 3200000, 241028⟩
  | 3 => ⟨239, 75, 34, 3200000, 240750⟩
  | _ => ⟨384, 128, 62, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 332, 8, 905890, 1122808, 0, 0, 0⟩, ⟨1, 196, 4, 1122809, 1943893, 43692018055, 43376165252, 0⟩, ⟨2, 200, 3, 1943894, 3465029, 94949820120, 94707827976, 0⟩, ⟨3, 239, 3, 3465030, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_121_61, tailRank_121_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | _ => (baseRank_121_61, tailRank_121_61)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => rank_eq_121_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1200785, 261479916, 94279587, 67403541490)
  | 1 => (243576, 32270658, 10748233, 5104045014)
  | 2 => (243576, 32270658, 10748233, 5104045014)
  | 3 => (243576, 32270658, 10748233, 5104045014)
  | _ => (1200785, 261479916, 94279587, 67403541490)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 7) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_377_121_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_232_68_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_232_68_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_232_68_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2601 2900 5601749 (384, 128, 62, 4200000) 7 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 7 7 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p7

namespace p8
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 1500⟩
  | 1 => ⟨300, 93, 43, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 160697⟩
  | 3 => ⟨239, 75, 34, 3200000, 240874⟩
  | _ => ⟨384, 128, 62, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 334, 8, 1036961, 1122963, 0, 0, 0⟩, ⟨1, 256, 5, 1122964, 1963575, 111998077907, 110850553261, 0⟩, ⟨2, 218, 4, 1963576, 3229336, 0, 0, 0⟩, ⟨3, 229, 3, 3229337, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_93_43.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | 1 => (571098, 98518706, 34375264, 20185283404)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_300_93_43.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_121_61, tailRank_121_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_86_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_86_42)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | _ => (baseRank_121_61, tailRank_121_61)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => rank_eq_121_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_86_42.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1197003, 260054102, 93975136, 66866009612)
  | 1 => (483750, 80715945, 27024640, 16065166575)
  | 2 => (242352, 31986690, 10692966, 5038164438)
  | 3 => (242352, 31986690, 10692966, 5038164438)
  | _ => (1197003, 260054102, 93975136, 66866009612)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 8) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_376_121_61.symm
  | 1, _ => groupStats_292_86_42.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_231_68_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_231_68_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2601 2900 5601749 (384, 128, 62, 4200000) 8 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 8 7 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p8

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 21428⟩
  | 1 => ⟨239, 75, 34, 3200000, 9699⟩
  | 2 => ⟨239, 75, 34, 3200000, 240898⟩
  | _ => ⟨239, 75, 34, 3200000, 21428⟩
private def bonds : List AQInterval := [⟨0, 203, 4, 1168032, 2116999, 47806809300, 47328170220, 0⟩, ⟨1, 222, 4, 2117000, 3418263, 0, 0, 0⟩, ⟨2, 231, 3, 3418264, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (241128, 31703946, 10637699, 4972850574)
  | 1 => (241128, 31703946, 10637699, 4972850574)
  | 2 => (241128, 31703946, 10637699, 4972850574)
  | _ => (241128, 31703946, 10637699, 4972850574)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 7) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_230_68_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_230_68_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_230_68_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 9 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 9 7 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 241047⟩
  | 2 => ⟨239, 75, 34, 3200000, 240973⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 208, 4, 1299103, 2296356, 11722756179, 11248593776, 0⟩, ⟨1, 205, 3, 2296357, 3695590, 62012224515, 61776063507, 0⟩, ⟨2, 232, 3, 3695591, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (239904, 31422426, 10582432, 4908100974)
  | 1 => (239904, 31422426, 10582432, 4908100974)
  | 2 => (239904, 31422426, 10582432, 4908100974)
  | _ => (239904, 31422426, 10582432, 4908100974)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 7) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_229_68_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_229_68_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_229_68_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 10 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 7 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 241033⟩
  | 2 => ⟨239, 75, 34, 3200000, 240991⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 213, 4, 1430174, 2435241, 966582393, 493754429, 0⟩, ⟨1, 208, 3, 2435242, 3864799, 46345024515, 46110807219, 0⟩, ⟨2, 234, 3, 3864800, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (238680, 31142130, 10527165, 4843913190)
  | 1 => (238680, 31142130, 10527165, 4843913190)
  | 2 => (238680, 31142130, 10527165, 4843913190)
  | _ => (238680, 31142130, 10527165, 4843913190)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 7) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_228_68_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_228_68_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_228_68_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 11 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 7 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 240946⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 275, 5, 1561245, 2478162, 0, 0, 0⟩, ⟨1, 212, 3, 2478163, 3794034, 23032695611, 22675307081, 0⟩, ⟨2, 235, 3, 3794035, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_300_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_86_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_86_42)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_86_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_86_42)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_86_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (476010, 78467475, 26582256, 15411976365)
  | 1 => (237456, 30863058, 10471898, 4780284774)
  | 2 => (237456, 30863058, 10471898, 4780284774)
  | _ => (476010, 78467475, 26582256, 15411976365)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 7) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_288_86_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_227_68_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_227_68_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 12 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 7 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 1500⟩
  | 1 => ⟨384, 128, 62, 4200000, 47685⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 241197⟩
  | _ => ⟨360, 122, 59, 4100000, 1500⟩
private def bonds : List AQInterval := [⟨0, 327, 6, 1692316, 2048142, 191204788000, 188442209111, 0⟩, ⟨1, 325, 6, 2048143, 2923944, 38643524749, 36704396908, 0⟩, ⟨2, 197, 2, 2923945, 5357787, 48241287516, 47998948557, 0⟩, ⟨3, 249, 3, 5357788, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_59, tailRank_122_59)
  | 1 => (baseRank_128_62, tailRank_128_62)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_122_59, tailRank_122_59)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_122_59.symm
  | 1, _ => rank_eq_128_62.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1152000, 241264960, 90996920, 59536356160)
  | 1 => (1354941, 302019585, 112370853, 79431072063)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1152000, 241264960, 90996920, 59536356160)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_360_122_59.symm
  | 1, _ => groupStats_384_128_62.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_115_58, tailRank_115_58)
  | 1 => (baseRank_121_61, tailRank_121_61)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | _ => (baseRank_115_58, tailRank_115_58)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => rank_eq_115_58.symm
  | 1, _ => rank_eq_121_61.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (994091, 200079207, 74096566, 47543007769)
  | 1 => (1178093, 252981762, 92452881, 64220916632)
  | 2 => (236232, 30585210, 10416631, 4717213278)
  | 3 => (236232, 30585210, 10416631, 4717213278)
  | _ => (994091, 200079207, 74096566, 47543007769)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_347_115_58.symm
  | 1, _ => groupStats_371_121_61.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_226_68_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_226_68_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2601 2900 5601749 (384, 128, 62, 4200000) 13 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 7 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 31905⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 240937⟩
  | _ => ⟨360, 122, 59, 4100000, 31905⟩
private def bonds : List AQInterval := [⟨0, 327, 6, 1823387, 2694140, 81363918345, 79497422448, 0⟩, ⟨1, 220, 3, 2694141, 4007686, 24968998255, 24727007699, 0⟩, ⟨2, 239, 3, 4007687, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_59, tailRank_122_59)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_122_59, tailRank_122_59)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1152000, 241264960, 90996920, 59536356160)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1152000, 241264960, 90996920, 59536356160)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_360_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_115_58, tailRank_115_58)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | _ => (baseRank_115_58, tailRank_115_58)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => rank_eq_115_58.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (990669, 198891773, 73834783, 47130968171)
  | 1 => (235008, 30308586, 10361364, 4654696254)
  | 2 => (235008, 30308586, 10361364, 4654696254)
  | _ => (990669, 198891773, 73834783, 47130968171)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_346_115_58.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_225_68_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_225_68_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 14 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 7 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 21429⟩
  | 1 => ⟨239, 75, 34, 3200000, 241165⟩
  | 2 => ⟨239, 75, 34, 3200000, 241066⟩
  | _ => ⟨360, 122, 59, 4100000, 21429⟩
private def bonds : List AQInterval := [⟨0, 332, 6, 1954458, 2998229, 0, 0, 0⟩, ⟨1, 211, 3, 2998230, 4799713, 0, 0, 0⟩, ⟨2, 246, 3, 4799714, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_59, tailRank_122_59)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_122_59, tailRank_122_59)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1152000, 241264960, 90996920, 59536356160)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1152000, 241264960, 90996920, 59536356160)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_360_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_115_58, tailRank_115_58)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | _ => (baseRank_115_58, tailRank_115_58)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => rank_eq_115_58.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (987247, 197707761, 73573000, 46721300019)
  | 1 => (233784, 30033186, 10306097, 4592731254)
  | 2 => (233784, 30033186, 10306097, 4592731254)
  | _ => (987247, 197707761, 73573000, 46721300019)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_345_115_58.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_224_68_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_224_68_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 15 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 7 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 241204⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 260, 4, 2085529, 3180684, 15206436449, 14428816592, 0⟩, ⟨1, 204, 2, 3180685, 5258806, 144305090201, 144050833327, 0⟩, ⟨2, 247, 3, 5258807, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_284_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_81_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_81_42)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_81_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_81_42)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_81_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (393477, 60446792, 20688108, 11054253868)
  | 1 => (232560, 29759010, 10250830, 4531315830)
  | 2 => (232560, 29759010, 10250830, 4531315830)
  | _ => (393477, 60446792, 20688108, 11054253868)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 7) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_268_81_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_223_68_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_223_68_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 16 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 16 7 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 241226⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 264, 4, 2216600, 3320273, 2085390283, 1310374953, 0⟩, ⟨1, 206, 2, 3320274, 5444040, 131796825586, 131544120518, 0⟩, ⟨2, 249, 3, 5444041, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_284_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_81_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_81_42)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_81_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_81_42)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_81_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (391755, 59985296, 20595407, 10930572940)
  | 1 => (231336, 29486058, 10195563, 4470447534)
  | 2 => (231336, 29486058, 10195563, 4470447534)
  | _ => (391755, 59985296, 20595407, 10930572940)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 7) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_267_81_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_222_68_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_222_68_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 17 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 7 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 241142⟩
  | 2 => ⟨239, 75, 34, 3200000, 241046⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 266, 4, 2347671, 3230579, 0, 0, 0⟩, ⟨1, 216, 3, 3230580, 4981690, 0, 0, 0⟩, ⟨2, 250, 3, 4981691, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_284_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_81_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_81_42)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_81_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_81_42)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_81_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (390033, 59525522, 20502706, 10807813282)
  | 1 => (230112, 29214330, 10140296, 4410123918)
  | 2 => (230112, 29214330, 10140296, 4410123918)
  | _ => (390033, 59525522, 20502706, 10807813282)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 7) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_266_81_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_221_68_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_221_68_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 18 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 18 7 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 9792⟩
  | 1 => ⟨239, 75, 34, 3200000, 240915⟩
  | 2 => ⟨239, 75, 34, 3200000, 241237⟩
  | _ => ⟨360, 122, 59, 4100000, 9792⟩
private def bonds : List AQInterval := [⟨0, 334, 5, 2478742, 3466855, 282182652325, 280588101428, 0⟩, ⟨1, 231, 3, 3466856, 5176125, 0, 0, 0⟩, ⟨2, 244, 3, 5176126, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_59, tailRank_122_59)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_122_59, tailRank_122_59)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1152000, 241264960, 90996920, 59536356160)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1152000, 241264960, 90996920, 59536356160)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_360_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_115_58, tailRank_115_58)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | _ => (baseRank_115_58, tailRank_115_58)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => rank_eq_115_58.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (973559, 193005933, 72525868, 45106204991)
  | 1 => (228888, 28943826, 10085029, 4350342534)
  | 2 => (228888, 28943826, 10085029, 4350342534)
  | _ => (973559, 193005933, 72525868, 45106204991)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_341_115_58.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_220_68_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_220_68_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 19 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 19 7 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 71185⟩
  | 1 => ⟨239, 75, 34, 3200000, 107237⟩
  | 2 => ⟨239, 75, 34, 3200000, 241298⟩
  | _ => ⟨360, 122, 59, 4100000, 71185⟩
private def bonds : List AQInterval := [⟨0, 339, 5, 2609813, 3644494, 198001452325, 196415052632, 0⟩, ⟨1, 235, 3, 3644495, 5413517, 0, 0, 0⟩, ⟨2, 245, 3, 5413518, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_59, tailRank_122_59)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_122_59, tailRank_122_59)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1152000, 241264960, 90996920, 59536356160)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1152000, 241264960, 90996920, 59536356160)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_360_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_115_58, tailRank_115_58)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | _ => (baseRank_115_58, tailRank_115_58)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => rank_eq_115_58.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (970137, 191839031, 72264085, 44708291409)
  | 1 => (227664, 28674546, 10029762, 4291100934)
  | 2 => (227664, 28674546, 10029762, 4291100934)
  | _ => (970137, 191839031, 72264085, 44708291409)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_340_115_58.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_219_68_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_219_68_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 20 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 7 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 31895⟩
  | 1 => ⟨239, 75, 34, 3200000, 9699⟩
  | 2 => ⟨239, 75, 34, 3200000, 241344⟩
  | _ => ⟨384, 128, 62, 4200000, 31895⟩
private def bonds : List AQInterval := [⟨0, 357, 5, 2740884, 3764378, 296003045681, 294167001272, 0⟩, ⟨1, 237, 3, 3764379, 5546122, 0, 0, 0⟩, ⟨2, 245, 3, 5546123, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_121_61, tailRank_121_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | _ => (baseRank_121_61, tailRank_121_61)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => rank_eq_121_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1147837, 241862682, 90017273, 60134495888)
  | 1 => (226440, 28406490, 9974495, 4232396670)
  | 2 => (226440, 28406490, 9974495, 4232396670)
  | _ => (1147837, 241862682, 90017273, 60134495888)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_363_121_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_218_68_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_218_68_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 21 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 7 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 14468⟩
  | 1 => ⟨239, 75, 34, 3200000, 4485⟩
  | 2 => ⟨239, 75, 34, 3200000, 241422⟩
  | _ => ⟨384, 128, 62, 4200000, 14468⟩
private def bonds : List AQInterval := [⟨0, 353, 5, 2871955, 3693043, 141199632416, 139452354428, 0⟩, ⟨1, 235, 3, 3693044, 5353375, 0, 0, 0⟩, ⟨2, 238, 3, 5353376, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_121_61, tailRank_121_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | _ => (baseRank_121_61, tailRank_121_61)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => rank_eq_121_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1144055, 240489816, 89712822, 59636145530)
  | 1 => (225216, 28139658, 9919228, 4174227294)
  | 2 => (225216, 28139658, 9919228, 4174227294)
  | _ => (1144055, 240489816, 89712822, 59636145530)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_362_121_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_217_68_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_217_68_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 22 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 7 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 6569⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 6569⟩
private def bonds : List AQInterval := [⟨0, 227, 3, 3003026, 4140424, 9416706975, 9061007679, 0⟩, ⟨1, 213, 2, 4140425, 5601749, 67174020744, 67015122288, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (223992, 27874050, 9863961, 4116590358)
  | 1 => (223992, 27874050, 9863961, 4116590358)
  | _ => (223992, 27874050, 9863961, 4116590358)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 7) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_216_68_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_216_68_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 23 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 7 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 47627⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 128, 62, 4200000, 47627⟩
private def bonds : List AQInterval := [⟨0, 358, 5, 3134097, 4165961, 44939832416, 43201653271, 0⟩, ⟨1, 220, 2, 4165962, 5601749, 83929200286, 83760101312, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_121_61, tailRank_121_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | _ => (baseRank_121_61, tailRank_121_61)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => rank_eq_121_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1136491, 237755430, 89103920, 58647663100)
  | 1 => (222768, 27609666, 9808694, 4059483414)
  | _ => (1136491, 237755430, 89103920, 58647663100)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_360_121_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_215_68_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 24 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 7 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 71183⟩
  | 1 => ⟨384, 128, 62, 4200000, 71363⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 128, 62, 4200000, 71183⟩
private def bonds : List AQInterval := [⟨0, 362, 5, 3265168, 3651646, 0, 0, 0⟩, ⟨1, 323, 4, 3651647, 4966705, 160206003090, 159001086255, 0⟩, ⟨2, 234, 2, 4966706, 5601749, 52015583015, 51843586735, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | 1 => (baseRank_128_62, tailRank_128_62)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | 1, _ => rank_eq_128_62.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | 1 => (1354941, 302019585, 112370853, 79431072063)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | 1, _ => groupStats_384_128_62.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_121_61, tailRank_121_61)
  | 1 => (baseRank_121_61, tailRank_121_61)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | _ => (baseRank_121_61, tailRank_121_61)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => rank_eq_121_61.symm
  | 1, _ => rank_eq_121_61.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1132709, 236393910, 88799469, 58157515900)
  | 1 => (1132709, 236393910, 88799469, 58157515900)
  | 2 => (221544, 27346506, 9753427, 4002904014)
  | _ => (1132709, 236393910, 88799469, 58157515900)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_359_121_61.symm
  | 1, _ => groupStats_359_121_61.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_214_68_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 25 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 7 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p25

namespace p26
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 1500⟩
  | 1 => ⟨360, 122, 59, 4100000, 47683⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨384, 128, 62, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 366, 5, 3396239, 3501728, 0, 0, 0⟩, ⟨1, 328, 4, 3501729, 4661566, 236948389829, 235770108121, 0⟩, ⟨2, 215, 2, 4661567, 5601749, 22540432500, 22391738532, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | 1 => (baseRank_122_59, tailRank_122_59)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | 1, _ => rank_eq_122_59.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | 1 => (1152000, 241264960, 90996920, 59536356160)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | 1, _ => groupStats_360_122_59.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_121_61, tailRank_121_61)
  | 1 => (baseRank_115_58, tailRank_115_58)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | _ => (baseRank_121_61, tailRank_121_61)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => rank_eq_121_61.symm
  | 1, _ => rank_eq_115_58.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1128927, 235036172, 88495018, 57670087958)
  | 1 => (949605, 184909481, 70693387, 42369508399)
  | 2 => (220320, 27084570, 9698160, 3946849710)
  | _ => (1128927, 235036172, 88495018, 57670087958)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 26) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_358_121_61.symm
  | 1, _ => groupStats_334_115_58.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_213_68_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 26 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 26 7 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p26

namespace p27
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 14462⟩
  | 1 => ⟨239, 75, 34, 3200000, 2351⟩
  | _ => ⟨360, 122, 59, 4100000, 14462⟩
private def bonds : List AQInterval := [⟨0, 332, 4, 3527310, 5374100, 264135429034, 262930379204, 0⟩, ⟨1, 233, 2, 5374101, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_59, tailRank_122_59)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_122_59, tailRank_122_59)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1152000, 241264960, 90996920, 59536356160)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1152000, 241264960, 90996920, 59536356160)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_360_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_115_58, tailRank_115_58)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | _ => (baseRank_115_58, tailRank_115_58)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => rank_eq_115_58.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (946183, 183766533, 70431604, 41987763767)
  | 1 => (219096, 26823858, 9642893, 3891318054)
  | _ => (946183, 183766533, 70431604, 41987763767)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 27) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_333_115_58.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_212_68_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 27 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 27 7 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p27

namespace p28
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 47673⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨360, 122, 59, 4100000, 47673⟩
private def bonds : List AQInterval := [⟨0, 334, 4, 3658381, 4868041, 180126459390, 178941595422, 0⟩, ⟨1, 216, 2, 4868042, 5601749, 8447635440, 8301857040, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_59, tailRank_122_59)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_122_59, tailRank_122_59)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1152000, 241264960, 90996920, 59536356160)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1152000, 241264960, 90996920, 59536356160)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_360_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_115_58, tailRank_115_58)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | _ => (baseRank_115_58, tailRank_115_58)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => rank_eq_115_58.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (942761, 182627007, 70169821, 41608301609)
  | 1 => (217872, 26564370, 9587626, 3836306598)
  | _ => (942761, 182627007, 70169821, 41608301609)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 28) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_332_115_58.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_211_68_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 28 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 28 7 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p28

namespace p29
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 71269⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨360, 122, 59, 4100000, 71269⟩
private def bonds : List AQInterval := [⟨0, 337, 4, 3789452, 5093031, 103009574600, 101838216175, 0⟩, ⟨1, 217, 2, 5093032, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_59, tailRank_122_59)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_122_59, tailRank_122_59)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1152000, 241264960, 90996920, 59536356160)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1152000, 241264960, 90996920, 59536356160)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_360_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_115_58, tailRank_115_58)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | _ => (baseRank_115_58, tailRank_115_58)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => rank_eq_115_58.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (939339, 181490903, 69908038, 41231115081)
  | 1 => (216648, 26306106, 9532359, 3781812894)
  | _ => (939339, 181490903, 69908038, 41231115081)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 29) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_331_115_58.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_210_68_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 29 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 29 7 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p29

namespace p30
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 14477⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨384, 128, 62, 4200000, 14477⟩
private def bonds : List AQInterval := [⟨0, 353, 4, 3920523, 5255332, 300603164542, 299210873235, 0⟩, ⟨1, 217, 2, 5255333, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_121_61, tailRank_121_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | _ => (baseRank_121_61, tailRank_121_61)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => rank_eq_121_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1113799, 229643040, 87277214, 55747417490)
  | 1 => (215424, 26049066, 9477092, 3727834494)
  | _ => (1113799, 229643040, 87277214, 55747417490)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 30) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_354_121_61.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_209_68_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 30 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 30 7 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p30

namespace p31
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 47647⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 128, 62, 4200000, 47647⟩
private def bonds : List AQInterval := [⟨0, 356, 4, 4051594, 5168078, 212911381330, 211534043822, 0⟩, ⟨1, 230, 2, 5168079, 5601749, 25097200286, 24935400157, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_121_61, tailRank_121_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | _ => (baseRank_121_61, tailRank_121_61)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => rank_eq_121_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1110017, 228304212, 86972763, 55273472378)
  | 1 => (214200, 25793250, 9421825, 3674368950)
  | _ => (1110017, 228304212, 86972763, 55273472378)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 31) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_353_121_61.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_208_68_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 31 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 31 7 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 14483⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 128, 62, 4200000, 14483⟩
private def bonds : List AQInterval := [⟨0, 354, 4, 4182665, 5458728, 83349882332, 82024889274, 0⟩, ⟨1, 230, 2, 5458729, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_121_61, tailRank_121_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | _ => (baseRank_121_61, tailRank_121_61)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => rank_eq_121_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1106235, 226969166, 86668312, 54802201140)
  | 1 => (212976, 25538658, 9366558, 3621413814)
  | _ => (1106235, 226969166, 86668312, 54802201140)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 32) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_352_121_61.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_207_68_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 32 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 32 7 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p32

namespace p33
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 47667⟩
  | _ => ⟨384, 128, 62, 4200000, 47667⟩
private def bonds : List AQInterval := [⟨0, 357, 4, 4313736, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_121_61, tailRank_121_61)
  | _ => (baseRank_121_61, tailRank_121_61)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => rank_eq_121_61.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1102453, 225637902, 86363861, 54333596212)
  | _ => (1102453, 225637902, 86363861, 54333596212)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 33) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_351_121_61.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 33 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 33 7 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p33

namespace p34
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 71239⟩
  | _ => ⟨384, 128, 62, 4200000, 71239⟩
private def bonds : List AQInterval := [⟨0, 361, 4, 4444807, 5601749, 28707831780, 27367934548, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_121_61, tailRank_121_61)
  | _ => (baseRank_121_61, tailRank_121_61)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => rank_eq_121_61.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1098671, 224310420, 86059410, 53867650030)
  | _ => (1098671, 224310420, 86059410, 53867650030)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 34) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_350_121_61.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 34 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 34 7 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p34

namespace p35
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 106594⟩
  | _ => ⟨384, 128, 62, 4200000, 106594⟩
private def bonds : List AQInterval := [⟨0, 365, 4, 4575878, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_121_61, tailRank_121_61)
  | _ => (baseRank_121_61, tailRank_121_61)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => rank_eq_121_61.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1094889, 222986720, 85754959, 53404355030)
  | _ => (1094889, 222986720, 85754959, 53404355030)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 35) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_349_121_61.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 35 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 35 7 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p35

namespace p36
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 106593⟩
  | _ => ⟨384, 128, 62, 4200000, 106593⟩
private def bonds : List AQInterval := [⟨0, 368, 4, 4706949, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_121_61, tailRank_121_61)
  | _ => (baseRank_121_61, tailRank_121_61)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => rank_eq_121_61.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1091107, 221666802, 85450508, 52943703648)
  | _ => (1091107, 221666802, 85450508, 52943703648)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 36) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_348_121_61.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 36 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 36 7 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p36

namespace p37
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 227, 2, 4838020, 5601749, 33596403193, 33434702711, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (206856, 24284058, 9090223, 3364208574)
  | _ => (206856, 24284058, 9090223, 3364208574)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 37) (b.w - 7) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_202_68_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 37 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 37 7 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p37

namespace p38
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 32014⟩
  | _ => ⟨239, 75, 34, 3200000, 32014⟩
private def bonds : List AQInterval := [⟨0, 222, 2, 4969091, 5601749, 22262017809, 22107526053, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (205632, 24036810, 9034956, 3314264478)
  | _ => (205632, 24036810, 9034956, 3314264478)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 38) (b.w - 7) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_201_68_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 38 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 38 7 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p38

namespace p39
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 1500⟩
  | _ => ⟨384, 128, 62, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 351, 3, 5100162, 5601749, 500931442294, 499868682822, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_121_61, tailRank_121_61)
  | _ => (baseRank_121_61, tailRank_121_61)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => rank_eq_121_61.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1079761, 217729740, 84537155, 51577535570)
  | _ => (1079761, 217729740, 84537155, 51577535570)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 39) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_345_121_61.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 39 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 39 7 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p39

namespace p40
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 235, 2, 5231233, 5601749, 18335591610, 18171185970, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (203184, 23545986, 8924422, 3215853654)
  | _ => (203184, 23545986, 8924422, 3215853654)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 40) (b.w - 7) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_199_68_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 40 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 40 7 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p40

namespace p41
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 239, 2, 5362304, 5601749, 25676380171, 25506522530, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (201960, 23302410, 8869155, 3167382030)
  | _ => (201960, 23302410, 8869155, 3167382030)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 41) (b.w - 7) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_198_68_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 41 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 41 7 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p41

theorem choose (d : Nat) (hd : 7 - 1 ≤ d) (hdHi : d ≤ 41)
    (hLive : lamStartExact d 7 2601 2900 ≤ 5601749) (hReg : Regular d 7 1) : HasBook d 7 1 := by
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
  | 34 => exact p34.offer
  | 35 => exact p35.offer
  | 36 => exact p36.offer
  | 37 => exact p37.offer
  | 38 => exact p38.offer
  | 39 => exact p39.offer
  | 40 => exact p40.offer
  | 41 => exact p41.offer
  | _ + 42 => omega

end R7H1

end Koala7000.Anchor25QCert.W11Regular7040

end BundlePiece1

section BundlePiece2

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.W11Regular7040

namespace R7H2

namespace p5
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 31871⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 128, 62, 4200000, 31871⟩
private def bonds : List AQInterval := [⟨0, 318, 8, 643748, 1441666, 149563760472, 145246329495, 0⟩, ⟨1, 207, 4, 1441667, 2468268, 1068000579, 750497844, 0⟩, ⟨1, 202, 2, 2468269, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_121_60, tailRank_121_60)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_32)
  | _ => (baseRank_121_60, tailRank_121_60)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 2)
  | 0, _ => rank_eq_121_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1208349, 264342890, 94888489, 68487179040)
  | 1 => (245421, 32761465, 10818368, 5224658593)
  | _ => (1208349, 264342890, 94888489, 68487179040)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 5) (b.w - 7) (b.u - 2)
  | 0, _ => groupStats_379_121_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_234_68_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 5 7 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 5 7 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p5

namespace p6
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 128, 62, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 322, 8, 774819, 1129746, 6604160472, 2300242581, 0⟩, ⟨1, 196, 4, 1129747, 2019081, 6546696700, 6073176452, 0⟩, ⟨1, 165, 1, 2019082, 5601749, 293339992059, 293185422554, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_121_60, tailRank_121_60)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_32)
  | _ => (baseRank_121_60, tailRank_121_60)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 2)
  | 0, _ => rank_eq_121_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1204567, 262909512, 94584038, 67943928778)
  | 1 => (244200, 32475751, 10763302, 5157801517)
  | _ => (1204567, 262909512, 94584038, 67943928778)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 6) (b.w - 7) (b.u - 2)
  | 0, _ => groupStats_378_121_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_233_68_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 6 7 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 6 7 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p6

namespace p7
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 1500⟩
  | 1 => ⟨300, 93, 43, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 241056⟩
  | 3 => ⟨239, 75, 34, 3200000, 240680⟩
  | _ => ⟨384, 128, 62, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 327, 8, 905890, 1076564, 0, 0, 0⟩, ⟨1, 252, 5, 1076565, 1905903, 94277902763, 93132576526, 0⟩, ⟨2, 198, 3, 1905904, 3322747, 87055428915, 86817907785, 0⟩, ⟨3, 240, 3, 3322748, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_93_43.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | 1 => (571098, 98518706, 34375264, 20185283404)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_300_93_43.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_121_60, tailRank_121_60)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_86_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_86_41)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_32)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_32)
  | _ => (baseRank_121_60, tailRank_121_60)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 2)
  | 0, _ => rank_eq_121_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_86_41.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1200785, 261479916, 94279587, 67403541490)
  | 1 => (484932, 81156397, 27071233, 16206078553)
  | 2 => (242979, 32191258, 10708236, 5091514648)
  | 3 => (242979, 32191258, 10708236, 5091514648)
  | _ => (1200785, 261479916, 94279587, 67403541490)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 7) (b.w - 7) (b.u - 2)
  | 0, _ => groupStats_377_121_60.symm
  | 1, _ => groupStats_293_86_41.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_232_68_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_232_68_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2601 2900 5601749 (384, 128, 62, 4200000) 7 7 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 7 7 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p7

namespace p8
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 2166⟩
  | 1 => ⟨239, 75, 34, 3200000, 160701⟩
  | 2 => ⟨239, 75, 34, 3200000, 240858⟩
  | _ => ⟨239, 75, 34, 3200000, 2166⟩
private def bonds : List AQInterval := [⟨0, 202, 4, 1036961, 1930495, 57886809300, 57406919670, 0⟩, ⟨1, 217, 4, 1930496, 3183140, 0, 0, 0⟩, ⟨2, 229, 3, 3183141, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_32)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_32)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (241758, 31907986, 10653170, 5025795544)
  | 1 => (241758, 31907986, 10653170, 5025795544)
  | 2 => (241758, 31907986, 10653170, 5025795544)
  | _ => (241758, 31907986, 10653170, 5025795544)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 8) (b.w - 7) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_231_68_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_231_68_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_231_68_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 8 7 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 8 7 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p8

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 241058⟩
  | 2 => ⟨239, 75, 34, 3200000, 240932⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 205, 4, 1168032, 2151543, 23436031685, 22960416105, 0⟩, ⟨1, 202, 3, 2151544, 3514885, 52735437726, 52505672388, 0⟩, ⟨2, 231, 3, 3514886, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_32)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_32)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (240537, 31625935, 10598104, 4960641763)
  | 1 => (240537, 31625935, 10598104, 4960641763)
  | 2 => (240537, 31625935, 10598104, 4960641763)
  | _ => (240537, 31625935, 10598104, 4960641763)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 7) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_230_68_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_230_68_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_230_68_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 9 7 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 9 7 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 241031⟩
  | 2 => ⟨239, 75, 34, 3200000, 240974⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 209, 4, 1299103, 2311832, 5573484355, 5100084847, 0⟩, ⟨1, 206, 3, 2311833, 3757089, 58911420120, 58673898990, 0⟩, ⟨2, 233, 3, 3757090, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_32)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_32)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (239316, 31345105, 10543038, 4896050863)
  | 1 => (239316, 31345105, 10543038, 4896050863)
  | 2 => (239316, 31345105, 10543038, 4896050863)
  | _ => (239316, 31345105, 10543038, 4896050863)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 7) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_229_68_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_229_68_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_229_68_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 10 7 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 7 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 6566⟩
  | 1 => ⟨239, 75, 34, 3200000, 241030⟩
  | 2 => ⟨239, 75, 34, 3200000, 240985⟩
  | _ => ⟨239, 75, 34, 3200000, 6566⟩
private def bonds : List AQInterval := [⟨0, 214, 4, 1430174, 2427370, 0, 0, 0⟩, ⟨1, 208, 3, 2427371, 3849029, 41717824515, 41484181281, 0⟩, ⟨2, 234, 3, 3849030, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_32)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_32)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (238095, 31065496, 10487972, 4832020402)
  | 1 => (238095, 31065496, 10487972, 4832020402)
  | 2 => (238095, 31065496, 10487972, 4832020402)
  | _ => (238095, 31065496, 10487972, 4832020402)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 7) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_228_68_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_228_68_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_228_68_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 11 7 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 7 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 270, 5, 1561245, 2302118, 0, 0, 0⟩, ⟨1, 207, 3, 2302119, 3541947, 16198890643, 15842349932, 0⟩, ⟨1, 211, 2, 3541948, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_300_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_86_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_86_41)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_86_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_86_41)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_86_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (475272, 78345337, 26519528, 15388040773)
  | 1 => (236874, 30787108, 10432906, 4768547938)
  | _ => (475272, 78345337, 26519528, 15388040773)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 7) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_288_86_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_227_68_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 12 7 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 7 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 9788⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 240919⟩
  | _ => ⟨360, 122, 59, 4100000, 9788⟩
private def bonds : List AQInterval := [⟨0, 327, 6, 1692316, 2546402, 191204788000, 188442209111, 0⟩, ⟨1, 216, 3, 2546403, 3836237, 34133802610, 33892403981, 0⟩, ⟨2, 237, 3, 3836238, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_59, tailRank_122_59)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_122_59, tailRank_122_59)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1152000, 241264960, 90996920, 59536356160)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1152000, 241264960, 90996920, 59536356160)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_360_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_115_57, tailRank_115_57)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_32)
  | _ => (baseRank_115_57, tailRank_115_57)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 2)
  | 0, _ => rank_eq_115_57.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (994091, 200079207, 74096566, 47543007769)
  | 1 => (235653, 30509941, 10377840, 4705631029)
  | 2 => (235653, 30509941, 10377840, 4705631029)
  | _ => (994091, 200079207, 74096566, 47543007769)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 7) (b.u - 2)
  | 0, _ => groupStats_347_115_57.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_226_68_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_226_68_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 13 7 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 7 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 31905⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 240925⟩
  | _ => ⟨360, 122, 59, 4100000, 31905⟩
private def bonds : List AQInterval := [⟨0, 327, 6, 1823387, 2672325, 81363918345, 79497422448, 0⟩, ⟨1, 219, 3, 2672326, 3974362, 39202589579, 38955388795, 0⟩, ⟨2, 239, 3, 3974363, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_59, tailRank_122_59)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_122_59, tailRank_122_59)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1152000, 241264960, 90996920, 59536356160)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1152000, 241264960, 90996920, 59536356160)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_360_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_115_57, tailRank_115_57)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_32)
  | _ => (baseRank_115_57, tailRank_115_57)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 2)
  | 0, _ => rank_eq_115_57.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (990669, 198891773, 73834783, 47130968171)
  | 1 => (234432, 30233995, 10322774, 4643267233)
  | 2 => (234432, 30233995, 10322774, 4643267233)
  | _ => (990669, 198891773, 73834783, 47130968171)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 7) (b.u - 2)
  | 0, _ => groupStats_346_115_57.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_225_68_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_225_68_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 14 7 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 7 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 21429⟩
  | 1 => ⟨239, 75, 34, 3200000, 241165⟩
  | 2 => ⟨239, 75, 34, 3200000, 241066⟩
  | _ => ⟨360, 122, 59, 4100000, 21429⟩
private def bonds : List AQInterval := [⟨0, 332, 6, 1954458, 2998229, 0, 0, 0⟩, ⟨1, 211, 3, 2998230, 4799713, 0, 0, 0⟩, ⟨2, 246, 3, 4799714, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_59, tailRank_122_59)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_122_59, tailRank_122_59)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1152000, 241264960, 90996920, 59536356160)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1152000, 241264960, 90996920, 59536356160)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_360_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_115_57, tailRank_115_57)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_32)
  | _ => (baseRank_115_57, tailRank_115_57)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 2)
  | 0, _ => rank_eq_115_57.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (987247, 197707761, 73573000, 46721300019)
  | 1 => (233211, 29959270, 10267708, 4581454108)
  | 2 => (233211, 29959270, 10267708, 4581454108)
  | _ => (987247, 197707761, 73573000, 46721300019)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 7) (b.u - 2)
  | 0, _ => groupStats_345_115_57.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_224_68_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_224_68_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 15 7 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 7 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 241204⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 260, 4, 2085529, 3180684, 15206436449, 14428816592, 0⟩, ⟨1, 204, 2, 3180685, 5258806, 139281988031, 139028354335, 0⟩, ⟨2, 247, 3, 5258807, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_284_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_81_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_81_41)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_81_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_81_41)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_81_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (393477, 60446792, 20688108, 11054253868)
  | 1 => (231990, 29685766, 10212642, 4520189212)
  | 2 => (231990, 29685766, 10212642, 4520189212)
  | _ => (393477, 60446792, 20688108, 11054253868)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 7) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_268_81_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_223_68_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_223_68_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 16 7 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 16 7 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 241226⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 264, 4, 2216600, 3320273, 2085390283, 1310374953, 0⟩, ⟨1, 206, 2, 3320274, 5444040, 126804380927, 126552295234, 0⟩, ⟨2, 249, 3, 5444041, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_284_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_81_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_81_41)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_81_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_81_41)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_81_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (391755, 59985296, 20595407, 10930572940)
  | 1 => (230769, 29413483, 10157576, 4459470103)
  | 2 => (230769, 29413483, 10157576, 4459470103)
  | _ => (391755, 59985296, 20595407, 10930572940)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 7) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_267_81_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_222_68_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_222_68_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 17 7 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 7 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 240950⟩
  | 2 => ⟨239, 75, 34, 3200000, 241140⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 274, 4, 2347671, 3270837, 71525073730, 70609296243, 0⟩, ⟨1, 226, 3, 3270838, 4894825, 0, 0, 0⟩, ⟨2, 244, 3, 4894826, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_300_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_86_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_86_41)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_86_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_86_41)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_86_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (463680, 75035821, 25857482, 14443140145)
  | 1 => (229548, 29142421, 10102510, 4399294339)
  | 2 => (229548, 29142421, 10102510, 4399294339)
  | _ => (463680, 75035821, 25857482, 14443140145)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 7) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_282_86_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_221_68_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_221_68_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 18 7 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 18 7 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 9791⟩
  | 1 => ⟨239, 75, 34, 3200000, 240909⟩
  | 2 => ⟨239, 75, 34, 3200000, 241264⟩
  | _ => ⟨360, 122, 59, 4100000, 9791⟩
private def bonds : List AQInterval := [⟨0, 336, 5, 2478742, 3509053, 292526915529, 290916754989, 0⟩, ⟨1, 232, 3, 3509054, 5253363, 0, 0, 0⟩, ⟨2, 244, 3, 5253364, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_59, tailRank_122_59)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_122_59, tailRank_122_59)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1152000, 241264960, 90996920, 59536356160)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1152000, 241264960, 90996920, 59536356160)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_360_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_115_57, tailRank_115_57)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_32)
  | _ => (baseRank_115_57, tailRank_115_57)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 2)
  | 0, _ => rank_eq_115_57.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (973559, 193005933, 72525868, 45106204991)
  | 1 => (228327, 28872580, 10047444, 4339659478)
  | 2 => (228327, 28872580, 10047444, 4339659478)
  | _ => (973559, 193005933, 72525868, 45106204991)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 7) (b.u - 2)
  | 0, _ => groupStats_341_115_57.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_220_68_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_220_68_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 19 7 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 19 7 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 71185⟩
  | 1 => ⟨239, 75, 34, 3200000, 71597⟩
  | 2 => ⟨239, 75, 34, 3200000, 241308⟩
  | _ => ⟨360, 122, 59, 4100000, 71185⟩
private def bonds : List AQInterval := [⟨0, 339, 5, 2609813, 3659513, 198001452325, 196415052632, 0⟩, ⟨1, 235, 3, 3659514, 5440535, 0, 0, 0⟩, ⟨2, 245, 3, 5440536, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_59, tailRank_122_59)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_122_59, tailRank_122_59)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1152000, 241264960, 90996920, 59536356160)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1152000, 241264960, 90996920, 59536356160)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_360_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_115_57, tailRank_115_57)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_32)
  | _ => (baseRank_115_57, tailRank_115_57)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 2)
  | 0, _ => rank_eq_115_57.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (970137, 191839031, 72264085, 44708291409)
  | 1 => (227106, 28603960, 9992378, 4280563078)
  | 2 => (227106, 28603960, 9992378, 4280563078)
  | _ => (970137, 191839031, 72264085, 44708291409)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 7) (b.u - 2)
  | 0, _ => groupStats_340_115_57.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_219_68_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_219_68_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 20 7 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 7 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 31895⟩
  | 1 => ⟨239, 75, 34, 3200000, 241132⟩
  | 2 => ⟨239, 75, 34, 3200000, 160976⟩
  | _ => ⟨384, 128, 62, 4200000, 31895⟩
private def bonds : List AQInterval := [⟨0, 357, 5, 2740884, 3737486, 296003045681, 294167001272, 0⟩, ⟨1, 225, 3, 3737487, 5501858, 0, 0, 0⟩, ⟨2, 246, 3, 5501859, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_121_60, tailRank_121_60)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_32)
  | _ => (baseRank_121_60, tailRank_121_60)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 2)
  | 0, _ => rank_eq_121_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1147837, 241862682, 90017273, 60134495888)
  | 1 => (225885, 28336561, 9937312, 4222002697)
  | 2 => (225885, 28336561, 9937312, 4222002697)
  | _ => (1147837, 241862682, 90017273, 60134495888)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 7) (b.u - 2)
  | 0, _ => groupStats_363_121_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_218_68_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_218_68_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 21 7 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 7 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 71654⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 224, 3, 2871955, 3260358, 5471393911, 5230097708, 0⟩, ⟨1, 219, 3, 3260359, 4206257, 0, 0, 0⟩, ⟨0, 210, 2, 4206258, 5601749, 44803813088, 44561900591, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_32)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_32)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (224664, 28070383, 9882246, 4163975893)
  | 1 => (224664, 28070383, 9882246, 4163975893)
  | _ => (224664, 28070383, 9882246, 4163975893)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 7) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_217_68_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_217_68_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 22 7 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 7 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 9699⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 9699⟩
private def bonds : List AQInterval := [⟨0, 225, 3, 3003026, 4130814, 2389506975, 2034679491, 0⟩, ⟨1, 212, 2, 4130815, 5601749, 61711623681, 61554568893, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_32)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_32)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (223443, 27805426, 9827180, 4106480224)
  | 1 => (223443, 27805426, 9827180, 4106480224)
  | _ => (223443, 27805426, 9827180, 4106480224)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 7) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_216_68_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_216_68_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 23 7 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 7 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 47627⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 128, 62, 4200000, 47627⟩
private def bonds : List AQInterval := [⟨0, 358, 5, 3134097, 4100278, 44939832416, 43201653271, 0⟩, ⟨1, 219, 2, 4100279, 5601749, 94671597386, 94500014383, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_121_60, tailRank_121_60)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_32)
  | _ => (baseRank_121_60, tailRank_121_60)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 2)
  | 0, _ => rank_eq_121_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1136491, 237755430, 89103920, 58647663100)
  | 1 => (222222, 27541690, 9772114, 4049513248)
  | _ => (1136491, 237755430, 89103920, 58647663100)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 7) (b.u - 2)
  | 0, _ => groupStats_360_121_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_215_68_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 24 7 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 7 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 1500⟩
  | 1 => ⟨384, 128, 62, 4200000, 31976⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 128, 62, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 362, 5, 3265168, 3565083, 0, 0, 0⟩, ⟨1, 330, 4, 3565084, 4613024, 333229017366, 331934013291, 0⟩, ⟨2, 228, 2, 4613025, 5601749, 66921188735, 66749614069, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | 1 => (baseRank_128_62, tailRank_128_62)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | 1, _ => rank_eq_128_62.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | 1 => (1354941, 302019585, 112370853, 79431072063)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | 1, _ => groupStats_384_128_62.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_121_60, tailRank_121_60)
  | 1 => (baseRank_121_60, tailRank_121_60)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_32)
  | _ => (baseRank_121_60, tailRank_121_60)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 2)
  | 0, _ => rank_eq_121_60.symm
  | 1, _ => rank_eq_121_60.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1132709, 236393910, 88799469, 58157515900)
  | 1 => (1132709, 236393910, 88799469, 58157515900)
  | 2 => (221001, 27279175, 9717048, 3993072523)
  | _ => (1132709, 236393910, 88799469, 58157515900)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 7) (b.u - 2)
  | 0, _ => groupStats_359_121_60.symm
  | 1, _ => groupStats_359_121_60.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_214_68_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 25 7 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 7 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p25

namespace p26
private def book : Nat → BankSpec
  | 0 => ⟨267, 84, 38, 3200000, 2351⟩
  | 1 => ⟨239, 75, 34, 3200000, 2351⟩
  | _ => ⟨267, 84, 38, 3200000, 2351⟩
private def bonds : List AQInterval := [⟨0, 251, 3, 3396239, 5127121, 35429102909, 34931326053, 0⟩, ⟨1, 230, 2, 5127122, 5601749, 22012400286, 21850982865, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_84_38, Koala7000.Anchor25QCert.RegularTail7040.tailRank_84_38)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_84_38, Koala7000.Anchor25QCert.RegularTail7040.tailRank_84_38)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_84_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (414258, 63718135, 22467406, 11627995379)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (414258, 63718135, 22467406, 11627995379)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_267_84_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_77_36, tailRank_77_36)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_32)
  | _ => (baseRank_77_36, tailRank_77_36)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 2)
  | 0, _ => rank_eq_77_36.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (316239, 43991668, 15745313, 7252080808)
  | 1 => (219780, 27017881, 9661982, 3937155607)
  | _ => (316239, 43991668, 15745313, 7252080808)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 26) (b.w - 7) (b.u - 2)
  | 0, _ => groupStats_241_77_36.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_213_68_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 26 7 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 26 7 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p26

namespace p27
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 14462⟩
  | 1 => ⟨239, 75, 34, 3200000, 2351⟩
  | _ => ⟨360, 122, 59, 4100000, 14462⟩
private def bonds : List AQInterval := [⟨0, 332, 4, 3527310, 5416472, 264135429034, 262930379204, 0⟩, ⟨1, 233, 2, 5416473, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_59, tailRank_122_59)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_122_59, tailRank_122_59)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1152000, 241264960, 90996920, 59536356160)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1152000, 241264960, 90996920, 59536356160)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_360_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_115_57, tailRank_115_57)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_32)
  | _ => (baseRank_115_57, tailRank_115_57)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 2)
  | 0, _ => rank_eq_115_57.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (946183, 183766533, 70431604, 41987763767)
  | 1 => (218559, 26757808, 9606916, 3881760058)
  | _ => (946183, 183766533, 70431604, 41987763767)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 27) (b.w - 7) (b.u - 2)
  | 0, _ => groupStats_333_115_57.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_212_68_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 27 7 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 27 7 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p27

namespace p28
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 47673⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨360, 122, 59, 4100000, 47673⟩
private def bonds : List AQInterval := [⟨0, 334, 4, 3658381, 4868041, 180126459390, 178941595422, 0⟩, ⟨1, 216, 2, 4868042, 5601749, 5567635440, 5422214340, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_59, tailRank_122_59)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_122_59, tailRank_122_59)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1152000, 241264960, 90996920, 59536356160)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1152000, 241264960, 90996920, 59536356160)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_360_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_115_57, tailRank_115_57)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_32)
  | _ => (baseRank_115_57, tailRank_115_57)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 2)
  | 0, _ => rank_eq_115_57.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (942761, 182627007, 70169821, 41608301609)
  | 1 => (217338, 26498956, 9551850, 3826883434)
  | _ => (942761, 182627007, 70169821, 41608301609)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 28) (b.w - 7) (b.u - 2)
  | 0, _ => groupStats_332_115_57.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_211_68_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 28 7 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 28 7 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p28

namespace p29
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 71269⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨360, 122, 59, 4100000, 71269⟩
private def bonds : List AQInterval := [⟨0, 337, 4, 3789452, 5093031, 103009574600, 101838216175, 0⟩, ⟨1, 217, 2, 5093032, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_59, tailRank_122_59)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_122_59, tailRank_122_59)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1152000, 241264960, 90996920, 59536356160)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1152000, 241264960, 90996920, 59536356160)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_360_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_115_57, tailRank_115_57)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_32)
  | _ => (baseRank_115_57, tailRank_115_57)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 2)
  | 0, _ => rank_eq_115_57.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (939339, 181490903, 69908038, 41231115081)
  | 1 => (216117, 26241325, 9496784, 3772523293)
  | _ => (939339, 181490903, 69908038, 41231115081)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 29) (b.w - 7) (b.u - 2)
  | 0, _ => groupStats_331_115_57.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_210_68_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 29 7 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 29 7 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p29

namespace p30
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 14477⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨384, 128, 62, 4200000, 14477⟩
private def bonds : List AQInterval := [⟨0, 353, 4, 3920523, 5255332, 300603164542, 299210873235, 0⟩, ⟨1, 217, 2, 5255333, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_121_60, tailRank_121_60)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_32)
  | _ => (baseRank_121_60, tailRank_121_60)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 2)
  | 0, _ => rank_eq_121_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1113799, 229643040, 87277214, 55747417490)
  | 1 => (214896, 25984915, 9441718, 3718677193)
  | _ => (1113799, 229643040, 87277214, 55747417490)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 30) (b.w - 7) (b.u - 2)
  | 0, _ => groupStats_354_121_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_209_68_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 30 7 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 30 7 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p30

namespace p31
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 47647⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 128, 62, 4200000, 47647⟩
private def bonds : List AQInterval := [⟨0, 356, 4, 4051594, 5227646, 212911381330, 211534043822, 0⟩, ⟨1, 230, 2, 5227647, 5601749, 5458806106, 5301752906, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_121_60, tailRank_121_60)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_32)
  | _ => (baseRank_121_60, tailRank_121_60)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 2)
  | 0, _ => rank_eq_121_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1110017, 228304212, 86972763, 55273472378)
  | 1 => (213675, 25729726, 9386652, 3665342692)
  | _ => (1110017, 228304212, 86972763, 55273472378)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 31) (b.w - 7) (b.u - 2)
  | 0, _ => groupStats_353_121_60.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_208_68_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 31 7 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 31 7 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 14483⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 128, 62, 4200000, 14483⟩
private def bonds : List AQInterval := [⟨0, 354, 4, 4182665, 5477387, 83349882332, 82024889274, 0⟩, ⟨1, 231, 2, 5477388, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_121_60, tailRank_121_60)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_32)
  | _ => (baseRank_121_60, tailRank_121_60)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 2)
  | 0, _ => rank_eq_121_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1106235, 226969166, 86668312, 54802201140)
  | 1 => (212454, 25475758, 9331586, 3612517348)
  | _ => (1106235, 226969166, 86668312, 54802201140)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 32) (b.w - 7) (b.u - 2)
  | 0, _ => groupStats_352_121_60.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_207_68_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 32 7 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 32 7 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p32

namespace p33
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 47663⟩
  | _ => ⟨384, 128, 62, 4200000, 47663⟩
private def bonds : List AQInterval := [⟨0, 358, 4, 4313736, 5601749, 3927882332, 2610396544, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_121_60, tailRank_121_60)
  | _ => (baseRank_121_60, tailRank_121_60)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 2)
  | 0, _ => rank_eq_121_60.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1102453, 225637902, 86363861, 54333596212)
  | _ => (1102453, 225637902, 86363861, 54333596212)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 33) (b.w - 7) (b.u - 2)
  | 0, _ => groupStats_351_121_60.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 33 7 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 33 7 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p33

namespace p34
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 106594⟩
  | _ => ⟨384, 128, 62, 4200000, 106594⟩
private def bonds : List AQInterval := [⟨0, 362, 4, 4444807, 5601749, 36977614950, 35630254515, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_121_60, tailRank_121_60)
  | _ => (baseRank_121_60, tailRank_121_60)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 2)
  | 0, _ => rank_eq_121_60.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1098671, 224310420, 86059410, 53867650030)
  | _ => (1098671, 224310420, 86059410, 53867650030)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 34) (b.w - 7) (b.u - 2)
  | 0, _ => groupStats_350_121_60.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 34 7 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 34 7 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p34

namespace p35
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 106594⟩
  | _ => ⟨384, 128, 62, 4200000, 106594⟩
private def bonds : List AQInterval := [⟨0, 365, 4, 4575878, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_121_60, tailRank_121_60)
  | _ => (baseRank_121_60, tailRank_121_60)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 2)
  | 0, _ => rank_eq_121_60.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1094889, 222986720, 85754959, 53404355030)
  | _ => (1094889, 222986720, 85754959, 53404355030)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 35) (b.w - 7) (b.u - 2)
  | 0, _ => groupStats_349_121_60.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 35 7 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 35 7 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p35

namespace p36
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 224, 2, 4706949, 5601749, 39932406106, 39771076025, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_32)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (207570, 24472096, 9111322, 3406258702)
  | _ => (207570, 24472096, 9111322, 3406258702)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 36) (b.w - 7) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_203_68_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 36 7 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 36 7 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p36

namespace p37
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 226, 2, 4838020, 5209846, 28210806106, 28050930236, 0⟩, ⟨0, 234, 2, 5209847, 5601749, 14034794494, 13872067370, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_32)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (206349, 24224233, 9056256, 3355942513)
  | _ => (206349, 24224233, 9056256, 3355942513)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 37) (b.w - 7) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_202_68_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 37 7 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 37 7 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p37

namespace p38
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 14481⟩
  | _ => ⟨384, 128, 62, 4200000, 14481⟩
private def bonds : List AQInterval := [⟨0, 373, 4, 4969091, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_121_60, tailRank_121_60)
  | _ => (baseRank_121_60, tailRank_121_60)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 2)
  | 0, _ => rank_eq_121_60.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1083543, 219038312, 84841606, 52030301482)
  | _ => (1083543, 219038312, 84841606, 52030301482)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 38) (b.w - 7) (b.u - 2)
  | 0, _ => groupStats_346_121_60.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 38 7 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 38 7 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p38

namespace p39
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 1737⟩
  | _ => ⟨384, 128, 62, 4200000, 1737⟩
private def bonds : List AQInterval := [⟨0, 350, 3, 5100162, 5601749, 490897654902, 489840849239, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_121_60, tailRank_121_60)
  | _ => (baseRank_121_60, tailRank_121_60)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 2)
  | 0, _ => rank_eq_121_60.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1079761, 217729740, 84537155, 51577535570)
  | _ => (1079761, 217729740, 84537155, 51577535570)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 39) (b.w - 7) (b.u - 2)
  | 0, _ => groupStats_345_121_60.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 39 7 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 39 7 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p39

namespace p40
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 236, 2, 5231233, 5601749, 17113188735, 16947793374, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_32)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (202686, 23487970, 8891058, 3207951208)
  | _ => (202686, 23487970, 8891058, 3207951208)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 40) (b.w - 7) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_199_68_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 40 7 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 40 7 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p40

namespace p41
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 239, 2, 5362304, 5601749, 22306780171, 22137340571, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_32)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (201465, 23244991, 8835992, 3159598387)
  | _ => (201465, 23244991, 8835992, 3159598387)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 41) (b.w - 7) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_198_68_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 41 7 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 41 7 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p41

theorem choose (d : Nat) (hd : 7 - 2 ≤ d) (hdHi : d ≤ 41)
    (hLive : lamStartExact d 7 2601 2900 ≤ 5601749) (hReg : Regular d 7 2) : HasBook d 7 2 := by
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
  | 34 => exact p34.offer
  | 35 => exact p35.offer
  | 36 => exact p36.offer
  | 37 => exact p37.offer
  | 38 => exact p38.offer
  | 39 => exact p39.offer
  | 40 => exact p40.offer
  | 41 => exact p41.offer
  | _ + 42 => omega

end R7H2

end Koala7000.Anchor25QCert.W11Regular7040

end BundlePiece2

section BundlePiece3

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.W11Regular7040

namespace R7H3

namespace p4
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 240797⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 254, 6, 512677, 1430353, 0, 0, 0⟩, ⟨1, 188, 3, 1430354, 2648130, 40274937423, 39915409777, 0⟩, ⟨2, 223, 3, 2648131, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_300_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_86_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_86_40)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_31)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_86_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_86_40)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_86_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (489458, 82650957, 27295586, 16667164487)
  | 1 => (245632, 32912560, 10806784, 5270383248)
  | 2 => (245632, 32912560, 10806784, 5270383248)
  | _ => (489458, 82650957, 27295586, 16667164487)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 4) (b.w - 7) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_296_86_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_235_68_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_235_68_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 4 7 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 4 7 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p4

namespace p5
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 240955⟩
  | 2 => ⟨239, 75, 34, 3200000, 241164⟩
  | _ => ⟨384, 128, 62, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 318, 8, 643748, 1120393, 125409560472, 121094412642, 0⟩, ⟨1, 196, 4, 1120394, 2073947, 27055218055, 26741429255, 0⟩, ⟨2, 184, 2, 2073948, 5601749, 187545235440, 187377237744, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_121_59, tailRank_121_59)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_31)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_31)
  | _ => (baseRank_121_59, tailRank_121_59)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 3)
  | 0, _ => rank_eq_121_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1207710, 264202470, 94811490, 68450886000)
  | 1 => (244416, 32626800, 10752048, 5203229648)
  | 2 => (244416, 32626800, 10752048, 5203229648)
  | _ => (1207710, 264202470, 94811490, 68450886000)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 5) (b.w - 7) (b.u - 3)
  | 0, _ => groupStats_379_121_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_234_68_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_234_68_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 5 7 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 5 7 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p5

namespace p6
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 21439⟩
  | 2 => ⟨239, 75, 34, 3200000, 241150⟩
  | 3 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 128, 62, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 322, 8, 774819, 998459, 0, 0, 0⟩, ⟨1, 193, 4, 998460, 1835019, 47276012218, 46957397486, 0⟩, ⟨2, 182, 2, 1835020, 3995057, 199218835440, 199049389488, 0⟩, ⟨3, 257, 3, 3995058, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_121_59, tailRank_121_59)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_31)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_31)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_31)
  | _ => (baseRank_121_59, tailRank_121_59)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 3)
  | 0, _ => rank_eq_121_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_31.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1203930, 262769850, 94507280, 67907923020)
  | 1 => (243200, 32342256, 10697312, 5136646352)
  | 2 => (243200, 32342256, 10697312, 5136646352)
  | 3 => (243200, 32342256, 10697312, 5136646352)
  | _ => (1203930, 262769850, 94507280, 67907923020)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 6) (b.w - 7) (b.u - 3)
  | 0, _ => groupStats_378_121_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_233_68_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_233_68_31.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_233_68_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2601 2900 5601749 (384, 128, 62, 4200000) 6 7 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 6 7 3 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p6

namespace p7
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 240922⟩
  | 2 => ⟨239, 75, 34, 3200000, 240804⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 199, 4, 905890, 1764097, 52191177480, 51858161970, 0⟩, ⟨1, 212, 4, 1764098, 2964179, 0, 0, 0⟩, ⟨2, 228, 3, 2964180, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_31)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_31)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_31)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (241984, 32058928, 10642576, 5070630928)
  | 1 => (241984, 32058928, 10642576, 5070630928)
  | 2 => (241984, 32058928, 10642576, 5070630928)
  | _ => (241984, 32058928, 10642576, 5070630928)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 7) (b.w - 7) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_232_68_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_232_68_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_232_68_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 7 7 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 7 7 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p7

namespace p8
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 241055⟩
  | 2 => ⟨239, 75, 34, 3200000, 240913⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 202, 4, 1036961, 2022577, 26486052039, 26010058066, 0⟩, ⟨1, 200, 3, 2022578, 3402296, 62178633319, 61945946855, 0⟩, ⟨2, 230, 3, 3402297, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_31)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_31)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_31)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (240768, 31776816, 10587840, 5005180944)
  | 1 => (240768, 31776816, 10587840, 5005180944)
  | 2 => (240768, 31776816, 10587840, 5005180944)
  | _ => (240768, 31776816, 10587840, 5005180944)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 8) (b.w - 7) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_231_68_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_231_68_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_231_68_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 8 7 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 8 7 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p8

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 241030⟩
  | 2 => ⟨239, 75, 34, 3200000, 240960⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 207, 4, 1168032, 2189500, 12656315913, 12182037691, 0⟩, ⟨1, 204, 3, 2189501, 3657282, 48085828915, 47853142451, 0⟩, ⟨2, 232, 3, 3657283, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_31)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_31)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_31)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (239552, 31495920, 10533104, 4940293968)
  | 1 => (239552, 31495920, 10533104, 4940293968)
  | 2 => (239552, 31495920, 10533104, 4940293968)
  | _ => (239552, 31495920, 10533104, 4940293968)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 7) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_230_68_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_230_68_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_230_68_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 9 7 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 9 7 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 47806⟩
  | 1 => ⟨239, 75, 34, 3200000, 241015⟩
  | 2 => ⟨239, 75, 34, 3200000, 240993⟩
  | _ => ⟨239, 75, 34, 3200000, 47806⟩
private def bonds : List AQInterval := [⟨0, 210, 4, 1299103, 2324996, 3134809300, 2661712340, 0⟩, ⟨1, 207, 3, 2324997, 3812226, 52591415731, 52352936243, 0⟩, ⟨2, 233, 3, 3812227, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_31)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_31)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_31)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (238336, 31216240, 10478368, 4875967568)
  | 1 => (238336, 31216240, 10478368, 4875967568)
  | 2 => (238336, 31216240, 10478368, 4875967568)
  | _ => (238336, 31216240, 10478368, 4875967568)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 7) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_229_68_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_229_68_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_229_68_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 10 7 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 7 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 14452⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 240900⟩
  | _ => ⟨384, 128, 62, 4200000, 14452⟩
private def bonds : List AQInterval := [⟨0, 342, 7, 1430174, 2348615, 0, 0, 0⟩, ⟨1, 209, 3, 2348616, 3663131, 7292756176, 6937320383, 0⟩, ⟨2, 235, 3, 3663132, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_121_59, tailRank_121_59)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_31)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_31)
  | _ => (baseRank_121_59, tailRank_121_59)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 3)
  | 0, _ => rank_eq_121_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1185030, 255663450, 92986230, 65235878820)
  | 1 => (237120, 30937776, 10423632, 4812199312)
  | 2 => (237120, 30937776, 10423632, 4812199312)
  | _ => (1185030, 255663450, 92986230, 65235878820)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 7) (b.u - 3)
  | 0, _ => groupStats_373_121_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_228_68_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_228_68_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 11 7 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 7 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨384, 128, 62, 4200000, 14487⟩
  | 2 => ⟨239, 75, 34, 3200000, 241113⟩
  | 3 => ⟨239, 75, 34, 3200000, 241095⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 267, 5, 1561245, 1911888, 0, 0, 0⟩, ⟨1, 321, 6, 1911889, 2747721, 148523874114, 146554257864, 0⟩, ⟨2, 194, 2, 2747722, 5062230, 145382029560, 145216928376, 0⟩, ⟨3, 249, 3, 5062231, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
  | 1 => (baseRank_128_62, tailRank_128_62)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_93_43.symm
  | 1, _ => rank_eq_128_62.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (1354941, 302019585, 112370853, 79431072063)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_300_93_43.symm
  | 1, _ => groupStats_384_128_62.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_86_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_86_40)
  | 1 => (baseRank_121_59, tailRank_121_59)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_31)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_86_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_86_40)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_86_40.symm
  | 1, _ => rank_eq_121_59.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_31.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (474042, 78141777, 26416218, 15348148403)
  | 1 => (1181250, 254253510, 92682020, 64709971200)
  | 2 => (235904, 30660528, 10368896, 4748986768)
  | 3 => (235904, 30660528, 10368896, 4748986768)
  | _ => (474042, 78141777, 26416218, 15348148403)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 7) (b.u - 3)
  | 0, _ => groupStats_288_86_40.symm
  | 1, _ => groupStats_372_121_59.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_227_68_31.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_227_68_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2601 2900 5601749 (384, 128, 62, 4200000) 12 7 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 7 3 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 6687⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 240919⟩
  | _ => ⟨360, 122, 59, 4100000, 6687⟩
private def bonds : List AQInterval := [⟨0, 323, 6, 1692316, 2581556, 174530088000, 171769123710, 0⟩, ⟨1, 217, 3, 2581557, 3894871, 27784998255, 27542658339, 0⟩, ⟨2, 238, 3, 3894872, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_59, tailRank_122_59)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_122_59, tailRank_122_59)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1152000, 241264960, 90996920, 59536356160)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1152000, 241264960, 90996920, 59536356160)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_360_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_115_56, tailRank_115_56)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_31)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_31)
  | _ => (baseRank_115_56, tailRank_115_56)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 3)
  | 0, _ => rank_eq_115_56.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (993510, 199961700, 74030042, 47515156110)
  | 1 => (234688, 30384496, 10314160, 4686327504)
  | 2 => (234688, 30384496, 10314160, 4686327504)
  | _ => (993510, 199961700, 74030042, 47515156110)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 7) (b.u - 3)
  | 0, _ => groupStats_347_115_56.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_226_68_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_226_68_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 13 7 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 7 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 128, 62, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 348, 6, 1823387, 2396014, 284451999807, 282201835170, 0⟩, ⟨1, 211, 3, 2396015, 3529836, 38565811349, 38327332258, 0⟩, ⟨1, 216, 2, 3529837, 5601749, 131474788735, 131295205388, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_121_59, tailRank_121_59)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_31)
  | _ => (baseRank_121_59, tailRank_121_59)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 3)
  | 0, _ => rank_eq_121_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1173690, 251444970, 92073600, 63666596700)
  | 1 => (233472, 30109680, 10259424, 4624219088)
  | _ => (1173690, 251444970, 92073600, 63666596700)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 7) (b.u - 3)
  | 0, _ => groupStats_370_121_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_225_68_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 14 7 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 7 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 241165⟩
  | 2 => ⟨239, 75, 34, 3200000, 241066⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 256, 4, 1954458, 2998229, 33505652618, 32724400366, 0⟩, ⟨1, 211, 3, 2998230, 4799713, 0, 0, 0⟩, ⟨2, 246, 3, 4799714, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_284_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_81_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_81_40)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_31)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_81_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_81_40)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_81_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (395199, 60910010, 20780809, 11178859510)
  | 1 => (232256, 29836080, 10204688, 4562659088)
  | 2 => (232256, 29836080, 10204688, 4562659088)
  | _ => (395199, 60910010, 20780809, 11178859510)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 7) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_269_81_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_224_68_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_224_68_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 15 7 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 7 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 241204⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 260, 4, 2085529, 3180684, 15206436449, 14428816592, 0⟩, ⟨1, 204, 2, 3180685, 5258806, 130910151080, 130657556016, 0⟩, ⟨2, 247, 3, 5258807, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_284_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_81_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_81_40)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_31)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_81_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_81_40)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_81_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (393477, 60446792, 20688108, 11054253868)
  | 1 => (231040, 29563696, 10149952, 4501645072)
  | 2 => (231040, 29563696, 10149952, 4501645072)
  | _ => (393477, 60446792, 20688108, 11054253868)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 7) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_268_81_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_223_68_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_223_68_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 16 7 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 16 7 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 241226⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 264, 4, 2216600, 3320273, 2085390283, 1310374953, 0⟩, ⟨1, 206, 2, 3320274, 5444040, 118483639828, 118232586428, 0⟩, ⟨2, 249, 3, 5444041, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_284_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_81_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_81_40)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_31)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_81_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_81_40)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_81_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (391755, 59985296, 20595407, 10930572940)
  | 1 => (229824, 29292528, 10095216, 4441174608)
  | 2 => (229824, 29292528, 10095216, 4441174608)
  | _ => (391755, 59985296, 20595407, 10930572940)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 7) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_267_81_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_222_68_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_222_68_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 17 7 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 7 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 240916⟩
  | 2 => ⟨239, 75, 34, 3200000, 241195⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 277, 4, 2347671, 3348711, 63116518159, 62201783858, 0⟩, ⟨1, 229, 3, 3348712, 5053807, 0, 0, 0⟩, ⟨2, 244, 3, 5053808, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_300_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_86_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_86_40)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_31)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_86_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_86_40)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_86_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (462480, 74840826, 25756692, 14405693170)
  | 1 => (228608, 29022576, 10040480, 4381245264)
  | 2 => (228608, 29022576, 10040480, 4381245264)
  | _ => (462480, 74840826, 25756692, 14405693170)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 7) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_282_86_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_221_68_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_221_68_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 18 7 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 18 7 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 14445⟩
  | 1 => ⟨239, 75, 34, 3200000, 107239⟩
  | 2 => ⟨239, 75, 34, 3200000, 241260⟩
  | _ => ⟨360, 122, 59, 4100000, 14445⟩
private def bonds : List AQInterval := [⟨0, 337, 5, 2478742, 3532361, 287861097210, 286244115813, 0⟩, ⟨1, 233, 3, 3532362, 5302279, 0, 0, 0⟩, ⟨2, 245, 3, 5302280, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_59, tailRank_122_59)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_122_59, tailRank_122_59)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1152000, 241264960, 90996920, 59536356160)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1152000, 241264960, 90996920, 59536356160)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_360_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_115_56, tailRank_115_56)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_31)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_31)
  | _ => (baseRank_115_56, tailRank_115_56)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 3)
  | 0, _ => rank_eq_115_56.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (972990, 192892560, 72460718, 45079777530)
  | 1 => (227392, 28753840, 9985744, 4321854608)
  | 2 => (227392, 28753840, 9985744, 4321854608)
  | _ => (972990, 192892560, 72460718, 45079777530)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 7) (b.u - 3)
  | 0, _ => groupStats_341_115_56.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_220_68_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_220_68_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 19 7 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 19 7 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 71179⟩
  | 1 => ⟨239, 75, 34, 3200000, 241148⟩
  | 2 => ⟨239, 75, 34, 3200000, 107414⟩
  | _ => ⟨360, 122, 59, 4100000, 71179⟩
private def bonds : List AQInterval := [⟨0, 340, 5, 2609813, 3663700, 193544733901, 191951451419, 0⟩, ⟨1, 223, 3, 3663701, 5452621, 0, 0, 0⟩, ⟨2, 246, 3, 5452622, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_59, tailRank_122_59)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_122_59, tailRank_122_59)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1152000, 241264960, 90996920, 59536356160)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1152000, 241264960, 90996920, 59536356160)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_360_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_115_56, tailRank_115_56)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_31)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_31)
  | _ => (baseRank_115_56, tailRank_115_56)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 3)
  | 0, _ => rank_eq_115_56.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (969570, 191726340, 72199164, 44682096510)
  | 1 => (226176, 28486320, 9931008, 4263000208)
  | 2 => (226176, 28486320, 9931008, 4263000208)
  | _ => (969570, 191726340, 72199164, 44682096510)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 7) (b.u - 3)
  | 0, _ => groupStats_340_115_56.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_219_68_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_219_68_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 20 7 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 7 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 241163⟩
  | 2 => ⟨239, 75, 34, 3200000, 161017⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 221, 3, 2740884, 3588966, 13068193911, 12825955230, 0⟩, ⟨1, 221, 3, 3588967, 5259451, 0, 0, 0⟩, ⟨2, 239, 3, 5259452, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_31)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_31)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_31)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (224960, 28220016, 9876272, 4204679632)
  | 1 => (224960, 28220016, 9876272, 4204679632)
  | 2 => (224960, 28220016, 9876272, 4204679632)
  | _ => (224960, 28220016, 9876272, 4204679632)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 7) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_218_68_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_218_68_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_218_68_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 21 7 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 7 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 9699⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 9699⟩
private def bonds : List AQInterval := [⟨0, 223, 3, 2871955, 3992583, 0, 0, 0⟩, ⟨1, 210, 2, 3992584, 5601749, 63533781370, 63289545186, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_31)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_31)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (223744, 27954928, 9821536, 4146890448)
  | 1 => (223744, 27954928, 9821536, 4146890448)
  | _ => (223744, 27954928, 9821536, 4146890448)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 7) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_217_68_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_217_68_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 22 7 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 7 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 31920⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 128, 62, 4200000, 31920⟩
private def bonds : List AQInterval := [⟨0, 355, 5, 3003026, 4105536, 143425590690, 141661537070, 0⟩, ⟨1, 212, 2, 4105537, 5601749, 72758017809, 72597261393, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_121_59, tailRank_121_59)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_31)
  | _ => (baseRank_121_59, tailRank_121_59)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 3)
  | 0, _ => rank_eq_121_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1139670, 238993650, 89335710, 59109186780)
  | 1 => (222528, 27691056, 9766800, 4089630224)
  | _ => (1139670, 238993650, 89335710, 59109186780)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 7) (b.u - 3)
  | 0, _ => groupStats_361_121_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_216_68_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 23 7 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 7 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 71173⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 128, 62, 4200000, 71173⟩
private def bonds : List AQInterval := [⟨0, 360, 5, 3134097, 3851845, 48169590690, 46414541030, 0⟩, ⟨1, 213, 2, 3851846, 5550047, 91330809025, 91164261173, 0⟩, ⟨1, 240, 2, 5550048, 5601749, 8098783015, 7932235163, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_121_59, tailRank_121_59)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_31)
  | _ => (baseRank_121_59, tailRank_121_59)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 3)
  | 0, _ => rank_eq_121_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1135890, 237629070, 89031500, 58616573400)
  | 1 => (221312, 27428400, 9712064, 4032896528)
  | _ => (1135890, 237629070, 89031500, 58616573400)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 7) (b.u - 3)
  | 0, _ => groupStats_360_121_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_215_68_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 24 7 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 7 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 1500⟩
  | 1 => ⟨360, 122, 59, 4100000, 14476⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨384, 128, 62, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 363, 5, 3265168, 3453937, 0, 0, 0⟩, ⟨1, 319, 4, 3453938, 4718557, 165969327541, 164852590361, 0⟩, ⟨2, 215, 2, 4718558, 5601749, 14706832500, 14559110388, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | 1 => (baseRank_122_59, tailRank_122_59)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | 1, _ => rank_eq_122_59.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | 1 => (1152000, 241264960, 90996920, 59536356160)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | 1, _ => groupStats_360_122_59.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_121_59, tailRank_121_59)
  | 1 => (baseRank_115_56, tailRank_115_56)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_31)
  | _ => (baseRank_121_59, tailRank_121_59)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 3)
  | 0, _ => rank_eq_121_59.symm
  | 1, _ => rank_eq_115_56.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1132110, 236268270, 88727290, 58126685400)
  | 1 => (952470, 185946540, 70891394, 42728489910)
  | 2 => (220096, 27166960, 9657328, 3976686928)
  | _ => (1132110, 236268270, 88727290, 58126685400)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 7) (b.u - 3)
  | 0, _ => groupStats_359_121_59.symm
  | 1, _ => groupStats_335_115_56.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_214_68_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 25 7 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 7 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p25

namespace p26
private def book : Nat → BankSpec
  | 0 => ⟨267, 84, 38, 3200000, 2351⟩
  | 1 => ⟨239, 75, 34, 3200000, 2351⟩
  | _ => ⟨267, 84, 38, 3200000, 2351⟩
private def bonds : List AQInterval := [⟨0, 254, 3, 3396239, 5270745, 21269362240, 20773342078, 0⟩, ⟨1, 231, 2, 5270746, 5601749, 2639603193, 2481743289, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_84_38, Koala7000.Anchor25QCert.RegularTail7040.tailRank_84_38)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_84_38, Koala7000.Anchor25QCert.RegularTail7040.tailRank_84_38)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_84_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (414258, 63718135, 22467406, 11627995379)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (414258, 63718135, 22467406, 11627995379)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_267_84_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularHigh7040.baseRank_77_35, Koala7000.Anchor25QCert.RegularHigh7040.tailRank_77_35)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_31)
  | _ => (Koala7000.Anchor25QCert.RegularHigh7040.baseRank_77_35, Koala7000.Anchor25QCert.RegularHigh7040.tailRank_77_35)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularHigh7040.rank_eq_77_35.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (315018, 43821042, 15654366, 7224021672)
  | 1 => (218880, 26906736, 9602592, 3920998992)
  | _ => (315018, 43821042, 15654366, 7224021672)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 26) (b.w - 7) (b.u - 3)
  | 0, _ => groupStats_241_77_35.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_213_68_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 26 7 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 26 7 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p26

namespace p27
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 21451⟩
  | 1 => ⟨239, 75, 34, 3200000, 2351⟩
  | _ => ⟨360, 122, 59, 4100000, 21451⟩
private def bonds : List AQInterval := [⟨0, 333, 4, 3527310, 5440764, 263704913890, 262493893577, 0⟩, ⟨1, 233, 2, 5440765, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_59, tailRank_122_59)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_122_59, tailRank_122_59)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1152000, 241264960, 90996920, 59536356160)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1152000, 241264960, 90996920, 59536356160)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_360_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_115_56, tailRank_115_56)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_31)
  | _ => (baseRank_115_56, tailRank_115_56)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 3)
  | 0, _ => rank_eq_115_56.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (945630, 183658560, 70368286, 41963158890)
  | 1 => (217664, 26647728, 9547856, 3865830288)
  | _ => (945630, 183658560, 70368286, 41963158890)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 27) (b.w - 7) (b.u - 3)
  | 0, _ => groupStats_333_115_56.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_212_68_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 27 7 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 27 7 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p27

namespace p28
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 47673⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨360, 122, 59, 4100000, 47673⟩
private def bonds : List AQInterval := [⟨0, 334, 4, 3658381, 4868041, 172971959390, 171787788187, 0⟩, ⟨1, 216, 2, 4868042, 5601749, 767635440, 622809840, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_59, tailRank_122_59)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_122_59, tailRank_122_59)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1152000, 241264960, 90996920, 59536356160)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1152000, 241264960, 90996920, 59536356160)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_360_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_115_56, tailRank_115_56)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_31)
  | _ => (baseRank_115_56, tailRank_115_56)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 3)
  | 0, _ => rank_eq_115_56.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (942210, 182519700, 70106732, 41583918510)
  | 1 => (216448, 26389936, 9493120, 3811178384)
  | _ => (942210, 182519700, 70106732, 41583918510)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 28) (b.w - 7) (b.u - 3)
  | 0, _ => groupStats_332_115_56.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_211_68_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 28 7 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 28 7 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p28

namespace p29
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 71269⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨360, 122, 59, 4100000, 71269⟩
private def bonds : List AQInterval := [⟨0, 337, 4, 3789452, 5093031, 95937074600, 94766401000, 0⟩, ⟨1, 217, 2, 5093032, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_59, tailRank_122_59)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_122_59, tailRank_122_59)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1152000, 241264960, 90996920, 59536356160)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1152000, 241264960, 90996920, 59536356160)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_360_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_115_56, tailRank_115_56)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_31)
  | _ => (baseRank_115_56, tailRank_115_56)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 3)
  | 0, _ => rank_eq_115_56.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (938790, 181384260, 69845178, 41206952430)
  | 1 => (215232, 26133360, 9438384, 3757040848)
  | _ => (938790, 181384260, 69845178, 41206952430)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 29) (b.w - 7) (b.u - 3)
  | 0, _ => groupStats_331_115_56.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_210_68_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 29 7 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 29 7 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p29

namespace p30
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | 1 => ⟨239, 75, 34, 3200000, 241227⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 196, 2, 3920523, 4945292, 26083114681, 25897055423, 0⟩, ⟨1, 213, 2, 4945293, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_31)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_31)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (230256, 28116160, 10490000, 4050029200)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (230256, 28116160, 10490000, 4050029200)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_210_71_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularHigh7040.baseRank_64_28, Koala7000.Anchor25QCert.RegularHigh7040.tailRank_64_28)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_31)
  | _ => (Koala7000.Anchor25QCert.RegularHigh7040.baseRank_64_28, Koala7000.Anchor25QCert.RegularHigh7040.tailRank_64_28)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularHigh7040.rank_eq_64_28.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (159877, 16848246, 6551970, 2085931314)
  | 1 => (214016, 25878000, 9383648, 3703415248)
  | _ => (159877, 16848246, 6551970, 2085931314)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 30) (b.w - 7) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_180_64_28.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_209_68_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 30 7 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 30 7 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p30

namespace p31
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 71210⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 128, 62, 4200000, 71210⟩
private def bonds : List AQInterval := [⟨0, 357, 4, 4051594, 5312089, 213432164542, 212048112970, 0⟩, ⟨1, 230, 2, 5312090, 5601749, 274806106, 118396046, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_121_59, tailRank_121_59)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_31)
  | _ => (baseRank_121_59, tailRank_121_59)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 3)
  | 0, _ => rank_eq_121_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1109430, 228182850, 86902030, 55244167020)
  | 1 => (212800, 25623856, 9328912, 3650299152)
  | _ => (1109430, 228182850, 86902030, 55244167020)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 31) (b.w - 7) (b.u - 3)
  | 0, _ => groupStats_353_121_59.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_208_68_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 31 7 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 31 7 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 31946⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 128, 62, 4200000, 31946⟩
private def bonds : List AQInterval := [⟨0, 355, 4, 4182665, 5510923, 84303265472, 82971488875, 0⟩, ⟨1, 231, 2, 5510924, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_121_59, tailRank_121_59)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_31)
  | _ => (baseRank_121_59, tailRank_121_59)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 3)
  | 0, _ => rank_eq_121_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1105650, 226848510, 86597820, 54773145000)
  | 1 => (211584, 25370928, 9274176, 3597690128)
  | _ => (1105650, 226848510, 86597820, 54773145000)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 32) (b.w - 7) (b.u - 3)
  | 0, _ => groupStats_352_121_59.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_207_68_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 32 7 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 32 7 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p32

namespace p33
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 71233⟩
  | _ => ⟨384, 128, 62, 4200000, 71233⟩
private def bonds : List AQInterval := [⟨0, 359, 4, 4313736, 5601749, 4923265472, 3598992175, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_121_59, tailRank_121_59)
  | _ => (baseRank_121_59, tailRank_121_59)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 3)
  | 0, _ => rank_eq_121_59.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1101870, 225517950, 86293610, 54304787880)
  | _ => (1101870, 225517950, 86293610, 54304787880)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 33) (b.w - 7) (b.u - 3)
  | 0, _ => groupStats_351_121_59.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 33 7 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 33 7 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p33

namespace p34
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 106594⟩
  | _ => ⟨384, 128, 62, 4200000, 106594⟩
private def bonds : List AQInterval := [⟨0, 362, 4, 4444807, 5601749, 29438614950, 28091967130, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_121_59, tailRank_121_59)
  | _ => (baseRank_121_59, tailRank_121_59)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 3)
  | 0, _ => rank_eq_121_59.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1098090, 224191170, 85989400, 53839088100)
  | _ => (1098090, 224191170, 85989400, 53839088100)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 34) (b.w - 7) (b.u - 3)
  | 0, _ => groupStats_350_121_59.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 34 7 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 34 7 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p34

namespace p35
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 106594⟩
  | _ => ⟨384, 128, 62, 4200000, 106594⟩
private def bonds : List AQInterval := [⟨0, 365, 4, 4575878, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_121_59, tailRank_121_59)
  | _ => (baseRank_121_59, tailRank_121_59)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 3)
  | 0, _ => rank_eq_121_59.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1094310, 222868170, 85685190, 53376038100)
  | _ => (1094310, 222868170, 85685190, 53376038100)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 35) (b.w - 7) (b.u - 3)
  | 0, _ => groupStats_349_121_59.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 35 7 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 35 7 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p35

namespace p36
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 226, 2, 4706949, 5576717, 38866800286, 38703291866, 0⟩, ⟨0, 232, 2, 5576718, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_31)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_31.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (206720, 24371376, 9055232, 3392276112)
  | _ => (206720, 24371376, 9055232, 3392276112)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 36) (b.w - 7) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_203_68_31.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 36 7 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 36 7 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p36

namespace p37
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 47662⟩
  | _ => ⟨384, 128, 62, 4200000, 47662⟩
private def bonds : List AQInterval := [⟨0, 370, 4, 4838020, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_121_59, tailRank_121_59)
  | _ => (baseRank_121_59, tailRank_121_59)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 3)
  | 0, _ => rank_eq_121_59.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1086750, 220233510, 85076770, 52457857200)
  | _ => (1086750, 220233510, 85076770, 52457857200)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 37) (b.w - 7) (b.u - 3)
  | 0, _ => groupStats_347_121_59.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 37 7 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 37 7 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p37

namespace p38
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 106528⟩
  | _ => ⟨384, 128, 62, 4200000, 106528⟩
private def bonds : List AQInterval := [⟨0, 381, 4, 4969091, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_121_59, tailRank_121_59)
  | _ => (baseRank_121_59, tailRank_121_59)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 3)
  | 0, _ => rank_eq_121_59.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1082970, 218921850, 84772560, 52002711180)
  | _ => (1082970, 218921850, 84772560, 52002711180)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 38) (b.w - 7) (b.u - 3)
  | 0, _ => groupStats_346_121_59.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 38 7 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 38 7 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p38

namespace p39
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 233, 2, 5100162, 5601749, 21330791610, 21166014378, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_31)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_31.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (203072, 23634480, 8891024, 3243420688)
  | _ => (203072, 23634480, 8891024, 3243420688)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 39) (b.w - 7) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_200_68_31.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 39 7 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 39 7 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p39

namespace p40
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 235, 2, 5231233, 5601749, 9657191610, 9493862634, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_31)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_31.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (201856, 23391280, 8836288, 3194780688)
  | _ => (201856, 23391280, 8836288, 3194780688)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 40) (b.w - 7) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_199_68_31.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 40 7 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 40 7 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p40

namespace p41
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 239, 2, 5362304, 5535723, 16690780171, 16522037306, 0⟩, ⟨0, 240, 2, 5535724, 5601749, 3855583015, 3689561585, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_31)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_31.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (200640, 23149296, 8781552, 3146625872)
  | _ => (200640, 23149296, 8781552, 3146625872)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 41) (b.w - 7) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_198_68_31.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 41 7 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 41 7 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p41

theorem choose (d : Nat) (hd : 7 - 3 ≤ d) (hdHi : d ≤ 41)
    (hLive : lamStartExact d 7 2601 2900 ≤ 5601749) (hReg : Regular d 7 3) : HasBook d 7 3 := by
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
  | 34 => exact p34.offer
  | 35 => exact p35.offer
  | 36 => exact p36.offer
  | 37 => exact p37.offer
  | 38 => exact p38.offer
  | 39 => exact p39.offer
  | 40 => exact p40.offer
  | 41 => exact p41.offer
  | _ + 42 => omega

end R7H3

end Koala7000.Anchor25QCert.W11Regular7040

end BundlePiece3

section BundlePiece4

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.W11Regular7040

namespace R8H1

namespace p7
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 240992⟩
  | 2 => ⟨239, 75, 34, 3200000, 240827⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 261, 5, 902989, 1959804, 0, 0, 0⟩, ⟨1, 202, 3, 1959805, 3451079, 50780211349, 50540216909, 0⟩, ⟨2, 235, 3, 3451080, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_300_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_85_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_85_42)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_85_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_85_42)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_85_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_67_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_67_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (475838, 79523598, 26288394, 15873172392)
  | 1 => (237405, 31397555, 10328605, 4963277585)
  | 2 => (237405, 31397555, 10328605, 4963277585)
  | _ => (475838, 79523598, 26288394, 15873172392)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 7) (b.w - 8) (b.u - 1)
  | 0, _ => groupStats_293_85_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_232_67_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_232_67_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 7 8 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 7 8 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p7

namespace p8
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 255, 5, 1034060, 1653335, 0, 0, 0⟩, ⟨1, 201, 3, 1653336, 2852963, 68511402610, 68265739010, 0⟩, ⟨1, 210, 2, 2852964, 5601749, 156479583015, 156294626670, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_300_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_85_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_85_42)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_85_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_85_42)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_85_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_67_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (473946, 78969242, 26181496, 15710746084)
  | 1 => (236215, 31121475, 10275650, 4899227025)
  | _ => (473946, 78969242, 26181496, 15710746084)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 8) (b.w - 8) (b.u - 1)
  | 0, _ => groupStats_292_85_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_231_67_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 8 8 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 8 8 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p8

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 1500⟩
  | 1 => ⟨384, 128, 62, 4200000, 31923⟩
  | 2 => ⟨239, 75, 34, 3200000, 240951⟩
  | 3 => ⟨239, 75, 34, 3200000, 240928⟩
  | _ => ⟨360, 122, 59, 4100000, 1500⟩
private def bonds : List AQInterval := [⟨0, 311, 6, 1165131, 1469365, 142099088000, 139341263980, 0⟩, ⟨1, 319, 6, 1469366, 2318746, 130085621679, 128017531564, 0⟩, ⟨2, 210, 3, 2318747, 3980589, 22815402610, 22575408170, 0⟩, ⟨3, 239, 3, 3980590, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_59, tailRank_122_59)
  | 1 => (baseRank_128_62, tailRank_128_62)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_122_59, tailRank_122_59)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_122_59.symm
  | 1, _ => rank_eq_128_62.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1152000, 241264960, 90996920, 59536356160)
  | 1 => (1354941, 302019585, 112370853, 79431072063)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1152000, 241264960, 90996920, 59536356160)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_360_122_59.symm
  | 1, _ => groupStats_384_128_62.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_114_58, tailRank_114_58)
  | 1 => (baseRank_120_61, tailRank_120_61)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_33)
  | _ => (baseRank_114_58, tailRank_114_58)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 1)
  | 0, _ => rank_eq_114_58.symm
  | 1, _ => rank_eq_120_61.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_67_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_67_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (992380, 201502759, 73372813, 48389093847)
  | 1 => (1175836, 254590820, 91567100, 65271549400)
  | 2 => (235025, 30846585, 10222695, 4835727435)
  | 3 => (235025, 30846585, 10222695, 4835727435)
  | _ => (992380, 201502759, 73372813, 48389093847)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 8) (b.u - 1)
  | 0, _ => groupStats_351_114_58.symm
  | 1, _ => groupStats_375_120_61.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_230_67_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_230_67_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2601 2900 5601749 (384, 128, 62, 4200000) 9 8 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 9 8 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 14451⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 241128⟩
  | _ => ⟨384, 128, 62, 4200000, 14451⟩
private def bonds : List AQInterval := [⟨0, 330, 6, 1296202, 1954308, 301928199807, 299676383253, 0⟩, ⟨1, 209, 3, 1954309, 3081348, 59944980955, 59691783089, 0⟩, ⟨2, 197, 2, 3081349, 5601749, 97775632500, 97617604665, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_120_61, tailRank_120_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_33)
  | _ => (baseRank_120_61, tailRank_120_61)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 1)
  | 0, _ => rank_eq_120_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_67_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_67_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1172115, 253195445, 91270030, 64748283775)
  | 1 => (233835, 30572885, 10169740, 4772776435)
  | 2 => (233835, 30572885, 10169740, 4772776435)
  | _ => (1172115, 253195445, 91270030, 64748283775)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 8) (b.u - 1)
  | 0, _ => groupStats_374_120_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_229_67_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_229_67_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 10 8 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 8 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 9809⟩
  | 1 => ⟨239, 75, 34, 3200000, 241272⟩
  | 2 => ⟨239, 75, 34, 3200000, 241129⟩
  | _ => ⟨384, 128, 62, 4200000, 9809⟩
private def bonds : List AQInterval := [⟨0, 329, 6, 1427273, 2723147, 206262270354, 203015303428, 0⟩, ⟨1, 186, 2, 2723148, 5340547, 106511653080, 106360711695, 0⟩, ⟨2, 252, 3, 5340548, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_120_61, tailRank_120_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_33)
  | _ => (baseRank_120_61, tailRank_120_61)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 1)
  | 0, _ => rank_eq_120_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_67_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_67_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1168394, 251803791, 90972960, 64227805179)
  | 1 => (232645, 30300375, 10116785, 4710371645)
  | 2 => (232645, 30300375, 10116785, 4710371645)
  | _ => (1168394, 251803791, 90972960, 64227805179)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 8) (b.u - 1)
  | 0, _ => groupStats_373_120_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_228_67_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_228_67_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 11 8 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 8 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 4644⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 241312⟩
  | _ => ⟨384, 128, 62, 4200000, 4644⟩
private def bonds : List AQInterval := [⟨0, 331, 6, 1558344, 2827203, 96864870354, 93628244087, 0⟩, ⟨1, 204, 2, 2827204, 5334539, 122369980982, 122118445432, 0⟩, ⟨2, 243, 3, 5334540, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_120_61, tailRank_120_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_33)
  | _ => (baseRank_120_61, tailRank_120_61)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 1)
  | 0, _ => rank_eq_120_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_67_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_67_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1164673, 250415858, 90675890, 63710106170)
  | 1 => (231455, 30029055, 10063830, 4648510685)
  | 2 => (231455, 30029055, 10063830, 4648510685)
  | _ => (1164673, 250415858, 90675890, 63710106170)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 8) (b.u - 1)
  | 0, _ => groupStats_372_120_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_227_67_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_227_67_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 12 8 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 8 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 14457⟩
  | 1 => ⟨239, 75, 34, 3200000, 240912⟩
  | 2 => ⟨239, 75, 34, 3200000, 241127⟩
  | _ => ⟨384, 128, 62, 4200000, 14457⟩
private def bonds : List AQInterval := [⟨0, 339, 6, 1689415, 2800416, 0, 0, 0⟩, ⟨1, 220, 3, 2800417, 4500123, 0, 0, 0⟩, ⟨2, 238, 3, 4500124, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_120_61, tailRank_120_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_33)
  | _ => (baseRank_120_61, tailRank_120_61)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 1)
  | 0, _ => rank_eq_120_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_67_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_67_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1160952, 249031646, 90378820, 63195179306)
  | 1 => (230265, 29758925, 10010875, 4587191175)
  | 2 => (230265, 29758925, 10010875, 4587191175)
  | _ => (1160952, 249031646, 90378820, 63195179306)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 8) (b.u - 1)
  | 0, _ => groupStats_371_120_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_226_67_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_226_67_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 13 8 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 8 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 240897⟩
  | 2 => ⟨239, 75, 34, 3200000, 241204⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 268, 4, 1820486, 2995488, 51227958492, 50314699116, 0⟩, ⟨1, 224, 3, 2995489, 4781574, 0, 0, 0⟩, ⟨2, 239, 3, 4781575, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_300_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_85_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_85_42)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_85_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_85_42)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_85_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_67_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_67_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (462594, 75682838, 25540108, 14759299016)
  | 1 => (229075, 29489985, 9957920, 4526410735)
  | 2 => (229075, 29489985, 9957920, 4526410735)
  | _ => (462594, 75682838, 25540108, 14759299016)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 8) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_286_85_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_225_67_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_225_67_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 14 8 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 8 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 241262⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 272, 4, 1951557, 3145109, 26820489328, 25910258003, 0⟩, ⟨1, 197, 2, 3145110, 5009044, 15394805337, 15156541395, 0⟩, ⟨2, 240, 3, 5009045, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_300_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_85_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_85_42)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_85_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_85_42)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_85_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_67_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_67_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (460702, 75141726, 25433210, 14604540984)
  | 1 => (227885, 29222235, 9904965, 4466166985)
  | 2 => (227885, 29222235, 9904965, 4466166985)
  | _ => (460702, 75141726, 25433210, 14604540984)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 8) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_285_85_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_224_67_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_224_67_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 15 8 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 8 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 6569⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 47905⟩
  | _ => ⟨239, 75, 34, 3200000, 6569⟩
private def bonds : List AQInterval := [⟨0, 211, 3, 2082628, 3268853, 42626585260, 42377245043, 0⟩, ⟨1, 198, 2, 3268854, 5101706, 2750099406, 2513404197, 0⟩, ⟨2, 242, 3, 5101707, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_33)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_33)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_67_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_67_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_67_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (226695, 28955675, 9852010, 4406457545)
  | 1 => (226695, 28955675, 9852010, 4406457545)
  | 2 => (226695, 28955675, 9852010, 4406457545)
  | _ => (226695, 28955675, 9852010, 4406457545)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 8) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_223_67_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_223_67_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_223_67_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 16 8 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 16 8 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 241135⟩
  | 2 => ⟨239, 75, 34, 3200000, 107431⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 215, 3, 2213699, 3268916, 25634628813, 25276917481, 0⟩, ⟨1, 217, 3, 3268917, 5028735, 0, 0, 0⟩, ⟨2, 237, 3, 5028736, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_33)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_33)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_67_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_67_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_67_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (225505, 28690305, 9799055, 4347280035)
  | 1 => (225505, 28690305, 9799055, 4347280035)
  | 2 => (225505, 28690305, 9799055, 4347280035)
  | _ => (225505, 28690305, 9799055, 4347280035)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 8) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_222_67_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_222_67_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_222_67_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 17 8 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 8 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 71638⟩
  | 2 => ⟨239, 75, 34, 3200000, 107516⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 218, 3, 2344770, 3457898, 9366250692, 9010557656, 0⟩, ⟨1, 225, 3, 3457899, 5280145, 0, 0, 0⟩, ⟨2, 232, 3, 5280146, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_33)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_33)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_67_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_67_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_67_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (224315, 28426125, 9746100, 4288632075)
  | 1 => (224315, 28426125, 9746100, 4288632075)
  | 2 => (224315, 28426125, 9746100, 4288632075)
  | _ => (224315, 28426125, 9746100, 4288632075)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 8) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_221_67_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_221_67_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_221_67_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 18 8 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 18 8 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1914⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1914⟩
private def bonds : List AQInterval := [⟨0, 220, 3, 2475841, 3597994, 0, 0, 0⟩, ⟨1, 213, 2, 3597995, 5446914, 83961203193, 83793254328, 0⟩, ⟨1, 242, 2, 5446915, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_33)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_33)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_67_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_67_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (223125, 28163135, 9693145, 4230511285)
  | 1 => (223125, 28163135, 9693145, 4230511285)
  | _ => (223125, 28163135, 9693145, 4230511285)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 8) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_220_67_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_220_67_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 19 8 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 19 8 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 71139⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 128, 62, 4200000, 71139⟩
private def bonds : List AQInterval := [⟨0, 351, 5, 2606912, 3430146, 120107066285, 118295828024, 0⟩, ⟨1, 209, 2, 3430147, 5091740, 91199609025, 91033077450, 0⟩, ⟨1, 237, 2, 5091741, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_120_61, tailRank_120_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_33)
  | _ => (baseRank_120_61, tailRank_120_61)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 1)
  | 0, _ => rank_eq_120_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_67_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1134905, 239446350, 88299330, 59667686190)
  | 1 => (221935, 27901335, 9640190, 4172915285)
  | _ => (1134905, 239446350, 88299330, 59667686190)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 8) (b.u - 1)
  | 0, _ => groupStats_364_120_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_219_67_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 20 8 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 8 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 1500⟩
  | 1 => ⟨360, 122, 59, 4100000, 6694⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨384, 128, 62, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 352, 5, 2737983, 2966919, 5459749084, 3692218935, 0⟩, ⟨1, 321, 4, 2966920, 4318758, 304135013890, 302920078760, 0⟩, ⟨2, 215, 2, 4318759, 5601749, 25884420744, 25730644779, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | 1 => (baseRank_122_59, tailRank_122_59)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | 1, _ => rank_eq_122_59.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | 1 => (1152000, 241264960, 90996920, 59536356160)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | 1, _ => groupStats_360_122_59.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_120_61, tailRank_120_61)
  | 1 => (baseRank_114_58, tailRank_114_58)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_33)
  | _ => (baseRank_120_61, tailRank_120_61)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 1)
  | 0, _ => rank_eq_120_61.symm
  | 1, _ => rank_eq_114_58.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_67_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1131184, 238091906, 88002260, 59174668574)
  | 1 => (952012, 187555615, 70311457, 43569874543)
  | 2 => (220745, 27640725, 9587235, 4115841695)
  | _ => (1131184, 238091906, 88002260, 59174668574)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 8) (b.u - 1)
  | 0, _ => groupStats_363_120_61.symm
  | 1, _ => groupStats_339_114_58.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_218_67_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 21 8 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 8 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 1500⟩
  | 1 => ⟨284, 88, 43, 2000000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨384, 128, 62, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 356, 5, 2869054, 2952042, 0, 0, 0⟩, ⟨1, 256, 3, 2952043, 4091391, 43697602640, 43107977631, 0⟩, ⟨2, 218, 2, 4091392, 5601749, 63231600286, 63065069108, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_43.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_284_88_43.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_120_61, tailRank_120_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_80_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_80_42)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_33)
  | _ => (baseRank_120_61, tailRank_120_61)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 1)
  | 0, _ => rank_eq_120_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_80_42.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_67_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1127463, 236741183, 87705190, 58684356125)
  | 1 => (374863, 56368973, 19461060, 10082091675)
  | 2 => (219555, 27381305, 9534280, 4059288135)
  | _ => (1127463, 236741183, 87705190, 58684356125)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 8) (b.u - 1)
  | 0, _ => groupStats_362_120_61.symm
  | 1, _ => groupStats_262_80_42.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_217_67_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 22 8 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 8 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 259, 3, 3000125, 4119864, 46310519036, 45720375364, 0⟩, ⟨1, 220, 2, 4119865, 5601749, 51807600286, 51642486398, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_284_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_80_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_80_42)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_80_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_80_42)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_80_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_67_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (373182, 55928551, 19371680, 9966701111)
  | 1 => (218365, 27123075, 9481325, 4003252225)
  | _ => (373182, 55928551, 19371680, 9966701111)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 8) (b.u - 1)
  | 0, _ => groupStats_261_80_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_216_67_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 23 8 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 8 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 14450⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨360, 122, 59, 4100000, 14450⟩
private def bonds : List AQInterval := [⟨0, 333, 4, 3131196, 4463456, 280268793740, 279008469997, 0⟩, ⟨1, 216, 2, 4463457, 5601749, 27916417809, 27761224554, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_59, tailRank_122_59)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_122_59, tailRank_122_59)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1152000, 241264960, 90996920, 59536356160)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1152000, 241264960, 90996920, 59536356160)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_360_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_114_58, tailRank_114_58)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_33)
  | _ => (baseRank_114_58, tailRank_114_58)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 1)
  | 0, _ => rank_eq_114_58.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_67_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (941920, 184144519, 69546118, 42416917367)
  | 1 => (217175, 26866035, 9428370, 3947731585)
  | _ => (941920, 184144519, 69546118, 42416917367)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 8) (b.u - 1)
  | 0, _ => groupStats_336_114_58.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_215_67_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 24 8 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 8 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 21446⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨360, 122, 59, 4100000, 21446⟩
private def bonds : List AQInterval := [⟨0, 330, 4, 3262267, 4632025, 170376598771, 169168613126, 0⟩, ⟨1, 217, 2, 4632026, 5601749, 14460420744, 14308062069, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_59, tailRank_122_59)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_122_59, tailRank_122_59)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1152000, 241264960, 90996920, 59536356160)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1152000, 241264960, 90996920, 59536356160)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_360_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_114_58, tailRank_114_58)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_33)
  | _ => (baseRank_114_58, tailRank_114_58)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 1)
  | 0, _ => rank_eq_114_58.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_67_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (938556, 183014215, 69291005, 42037135223)
  | 1 => (215985, 26610185, 9375415, 3892723835)
  | _ => (938556, 183014215, 69291005, 42037135223)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 8) (b.u - 1)
  | 0, _ => groupStats_335_114_58.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_214_67_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 25 8 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 8 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p25

namespace p26
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 47653⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨360, 122, 59, 4100000, 47653⟩
private def bonds : List AQInterval := [⟨0, 333, 4, 3393338, 4752877, 186460853575, 185233367687, 0⟩, ⟨1, 217, 2, 4752878, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_59, tailRank_122_59)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_122_59, tailRank_122_59)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1152000, 241264960, 90996920, 59536356160)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1152000, 241264960, 90996920, 59536356160)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_360_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_114_58, tailRank_114_58)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_33)
  | _ => (baseRank_114_58, tailRank_114_58)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 1)
  | 0, _ => rank_eq_114_58.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_67_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (935192, 181887275, 69035892, 41659610323)
  | 1 => (214795, 26355525, 9322460, 3838226595)
  | _ => (935192, 181887275, 69035892, 41659610323)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 26) (b.w - 8) (b.u - 1)
  | 0, _ => groupStats_334_114_58.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_213_67_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 26 8 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 26 8 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p26

namespace p27
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 21446⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 128, 62, 4200000, 21446⟩
private def bonds : List AQInterval := [⟨0, 352, 4, 3524409, 4627641, 309213047569, 307773504131, 0⟩, ⟨1, 212, 2, 4627642, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_120_61, tailRank_120_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_33)
  | _ => (baseRank_120_61, tailRank_120_61)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 1)
  | 0, _ => rank_eq_120_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_67_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1108858, 230043383, 86219840, 56273110915)
  | 1 => (213605, 26102055, 9269505, 3784237485)
  | _ => (1108858, 230043383, 86219840, 56273110915)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 27) (b.w - 8) (b.u - 1)
  | 0, _ => groupStats_357_120_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_212_67_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 27 8 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 27 8 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p27

namespace p28
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 31922⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 128, 62, 4200000, 31922⟩
private def bonds : List AQInterval := [⟨0, 352, 4, 3655480, 4942037, 202789314284, 201386316284, 0⟩, ⟨1, 230, 2, 4942038, 5601749, 10364394494, 10202122729, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_120_61, tailRank_120_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_33)
  | _ => (baseRank_120_61, tailRank_120_61)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 1)
  | 0, _ => rank_eq_120_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_67_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1105137, 228714986, 85922770, 55798873186)
  | 1 => (212415, 25849775, 9216550, 3730754125)
  | _ => (1105137, 228714986, 85922770, 55798873186)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 28) (b.w - 8) (b.u - 1)
  | 0, _ => groupStats_356_120_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_211_67_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 28 8 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 28 8 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p28

namespace p29
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 71180⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 128, 62, 4200000, 71180⟩
private def bonds : List AQInterval := [⟨0, 356, 4, 3786551, 5126040, 124648314284, 123252702469, 0⟩, ⟨1, 230, 2, 5126041, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_120_61, tailRank_120_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_33)
  | _ => (baseRank_120_61, tailRank_120_61)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 1)
  | 0, _ => rank_eq_120_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_67_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1101416, 227390310, 85625700, 55327288530)
  | 1 => (211225, 25598685, 9163595, 3677774135)
  | _ => (1101416, 227390310, 85625700, 55327288530)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 29) (b.w - 8) (b.u - 1)
  | 0, _ => groupStats_355_120_61.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_210_67_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 29 8 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 29 8 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p29

namespace p30
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 9821⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 128, 62, 4200000, 9821⟩
private def bonds : List AQInterval := [⟨0, 353, 4, 3917622, 5278210, 102690764542, 101317180669, 0⟩, ⟨1, 230, 2, 5278211, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_120_61, tailRank_120_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_33)
  | _ => (baseRank_120_61, tailRank_120_61)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 1)
  | 0, _ => rank_eq_120_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_67_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1097695, 226069355, 85328630, 54858349505)
  | 1 => (210035, 25348785, 9110640, 3625295135)
  | _ => (1097695, 226069355, 85328630, 54858349505)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 30) (b.w - 8) (b.u - 1)
  | 0, _ => groupStats_354_120_61.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_209_67_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 30 8 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 30 8 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p30

namespace p31
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 47643⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 128, 62, 4200000, 47643⟩
private def bonds : List AQInterval := [⟨0, 357, 4, 4048693, 5376456, 24549764542, 23183566854, 0⟩, ⟨1, 231, 2, 5376457, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_120_61, tailRank_120_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_33)
  | _ => (baseRank_120_61, tailRank_120_61)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 1)
  | 0, _ => rank_eq_120_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_67_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1093974, 224752121, 85031560, 54392048669)
  | 1 => (208845, 25100075, 9057685, 3573314745)
  | _ => (1093974, 224752121, 85031560, 54392048669)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 31) (b.w - 8) (b.u - 1)
  | 0, _ => groupStats_353_120_61.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_208_67_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 31 8 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 31 8 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 47643⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 128, 62, 4200000, 47643⟩
private def bonds : List AQInterval := [⟨0, 360, 4, 4179764, 5328733, 0, 0, 0⟩, ⟨1, 232, 2, 5328734, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_120_61, tailRank_120_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_33)
  | _ => (baseRank_120_61, tailRank_120_61)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 1)
  | 0, _ => rank_eq_120_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_67_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1090253, 223438608, 84734490, 53928378580)
  | 1 => (207655, 24852555, 9004730, 3521830585)
  | _ => (1090253, 223438608, 84734490, 53928378580)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 32) (b.w - 8) (b.u - 1)
  | 0, _ => groupStats_352_120_61.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_207_67_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 32 8 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 32 8 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p32

namespace p33
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | 1 => ⟨239, 75, 34, 3200000, 241604⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 207, 2, 4310835, 5468517, 217001568, 34151325, 0⟩, ⟨1, 170, 1, 5468518, 5601749, 96655849325, 96584039965, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_31)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_31)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (230256, 28116160, 10490000, 4050029200)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (230256, 28116160, 10490000, 4050029200)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_210_71_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_30)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_33)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_30)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_63_30.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_67_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (154411, 16004463, 6267704, 1948544029)
  | 1 => (206465, 24606225, 8951775, 3470840275)
  | _ => (154411, 16004463, 6267704, 1948544029)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 33) (b.w - 8) (b.u - 1)
  | 0, _ => groupStats_177_63_30.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_206_67_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 33 8 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 33 8 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p33

namespace p34
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 71171⟩
  | _ => ⟨384, 128, 62, 4200000, 71171⟩
private def bonds : List AQInterval := [⟨0, 372, 4, 4441906, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_120_61, tailRank_120_61)
  | _ => (baseRank_120_61, tailRank_120_61)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 1)
  | 0, _ => rank_eq_120_61.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1082811, 220822745, 84140350, 53008900875)
  | _ => (1082811, 220822745, 84140350, 53008900875)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 34) (b.w - 8) (b.u - 1)
  | 0, _ => groupStats_350_120_61.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 34 8 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 34 8 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p34

namespace p35
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 1500⟩
  | _ => ⟨360, 122, 59, 4100000, 1500⟩
private def bonds : List AQInterval := [⟨0, 334, 3, 4572977, 5601749, 373479032100, 372542511879, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_59, tailRank_122_59)
  | _ => (baseRank_122_59, tailRank_122_59)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_122_59.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1152000, 241264960, 90996920, 59536356160)
  | _ => (1152000, 241264960, 90996920, 59536356160)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_360_122_59.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_114_58, tailRank_114_58)
  | _ => (baseRank_114_58, tailRank_114_58)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 1)
  | 0, _ => rank_eq_114_58.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (904916, 171896195, 66739875, 38362352083)
  | _ => (904916, 171896195, 66739875, 38362352083)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 35) (b.w - 8) (b.u - 1)
  | 0, _ => groupStats_325_114_58.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 35 8 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 35 8 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p35

namespace p36
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 229, 2, 4704048, 5256688, 22255591610, 22090699645, 0⟩, ⟨0, 219, 2, 5256689, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_67_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (202895, 23874375, 8792910, 3320808645)
  | _ => (202895, 23874375, 8792910, 3320808645)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 36) (b.w - 8) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_203_67_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 36 8 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 36 8 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p36

namespace p37
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 230, 2, 4835119, 5059074, 8972394494, 8810295424, 0⟩, ⟨1, 226, 2, 5059075, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_33)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_33)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_67_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_67_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (201705, 23632805, 8739955, 3271769935)
  | 1 => (201705, 23632805, 8739955, 3271769935)
  | _ => (201705, 23632805, 8739955, 3271769935)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 37) (b.w - 8) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_202_67_33.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_202_67_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 37 8 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 37 8 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p37

namespace p38
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 2297⟩
  | _ => ⟨239, 75, 34, 3200000, 2297⟩
private def bonds : List AQInterval := [⟨0, 231, 2, 4966190, 5601749, 10447591610, 10284164575, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_67_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (200515, 23392425, 8687000, 3223213175)
  | _ => (200515, 23392425, 8687000, 3223213175)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 38) (b.w - 8) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_201_67_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 38 8 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 38 8 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p38

namespace p39
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 965⟩
  | _ => ⟨239, 75, 34, 3200000, 965⟩
private def bonds : List AQInterval := [⟨0, 227, 2, 5097261, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_67_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (199325, 23153235, 8634045, 3175135985)
  | _ => (199325, 23153235, 8634045, 3175135985)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 39) (b.w - 8) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_200_67_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 39 8 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 39 8 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p39

namespace p40
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 965⟩
  | _ => ⟨239, 75, 34, 3200000, 965⟩
private def bonds : List AQInterval := [⟨0, 229, 2, 5228332, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_67_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (198135, 22915235, 8581090, 3127535985)
  | _ => (198135, 22915235, 8581090, 3127535985)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 40) (b.w - 8) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_199_67_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 40 8 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 40 8 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p40

namespace p41
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 47718⟩
  | _ => ⟨360, 122, 59, 4100000, 47718⟩
private def bonds : List AQInterval := [⟨0, 331, 3, 5359403, 5601749, 37172603395, 36336651611, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_59, tailRank_122_59)
  | _ => (baseRank_122_59, tailRank_122_59)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_122_59.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1152000, 241264960, 90996920, 59536356160)
  | _ => (1152000, 241264960, 90996920, 59536356160)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_360_122_59.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_114_58, tailRank_114_58)
  | _ => (baseRank_114_58, tailRank_114_58)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 1)
  | 0, _ => rank_eq_114_58.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (884732, 165386855, 65209197, 36263031063)
  | _ => (884732, 165386855, 65209197, 36263031063)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 41) (b.w - 8) (b.u - 1)
  | 0, _ => groupStats_319_114_58.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 41 8 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 41 8 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p41

theorem choose (d : Nat) (hd : 8 - 1 ≤ d) (hdHi : d ≤ 41)
    (hLive : lamStartExact d 8 2601 2900 ≤ 5601749) (hReg : Regular d 8 1) : HasBook d 8 1 := by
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
  | 34 => exact p34.offer
  | 35 => exact p35.offer
  | 36 => exact p36.offer
  | 37 => exact p37.offer
  | 38 => exact p38.offer
  | 39 => exact p39.offer
  | 40 => exact p40.offer
  | 41 => exact p41.offer
  | _ + 42 => omega

end R8H1

end Koala7000.Anchor25QCert.W11Regular7040

end BundlePiece4
