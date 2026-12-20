import ProximityPrize.SubmissionLower.FirstRated7040RegularTailBundle005
import ProximityPrize.SubmissionLower.FirstRated7040RegularTailCacheBundle002
import ProximityPrize.SubmissionLower.FirstRated7040RegularTailCacheBundle004
import ProximityPrize.SubmissionLower.FirstRated7040RegularTailCacheBundle005
import ProximityPrize.SubmissionLower.FirstRated7040RegularTailCacheBundle007
import ProximityPrize.SubmissionLower.FirstRated7040RegularTailCacheBundle008
import ProximityPrize.SubmissionLower.FirstRated7040RegularTailCore
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle000
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle001
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle002
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle003
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle004
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle005
import ProximityPrize.SubmissionLower.FirstRated7040RegularTailCacheBundle000
import ProximityPrize.SubmissionLower.FirstRated7040RegularTailCacheBundle006
import ProximityPrize.SubmissionLower.FirstRated7040RegularTailCacheBundle001

section BundlePiece0

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularTail7040

namespace R6H1

namespace p5
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 242, 6, 647549, 1133805, 48933073296, 47761458012, 0⟩, ⟨1, 204, 5, 1133806, 1424288, 1339811635, 947264387, 0⟩, ⟨2, 205, 5, 1424289, 1770162, 0, 0, 0⟩, ⟨2, 204, 4, 1770163, 2263308, 0, 0, 0⟩, ⟨2, 202, 2, 2263309, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_82_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_82_42)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_82_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_82_42)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_82_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (421596, 67196199, 22460333, 12778662519)
  | 1 => (252229, 33729496, 11286912, 5381897604)
  | 2 => (252229, 33729496, 11286912, 5381897604)
  | _ => (421596, 67196199, 22460333, 12778662519)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 5) (b.w - 6) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_279_82_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_234_69_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_234_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 5 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 5 6 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p5

namespace p6
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 268869⟩
  | _ => ⟨239, 75, 34, 3200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 202, 5, 778620, 1278855, 55841711625, 55243898703, 0⟩, ⟨1, 209, 5, 1278856, 1567699, 0, 0, 0⟩, ⟨2, 209, 5, 1567700, 1921312, 0, 0, 0⟩, ⟨0, 207, 4, 1921313, 2395058, 0, 0, 0⟩, ⟨0, 203, 2, 2395059, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (250971, 33435124, 11229299, 5313014556)
  | 1 => (250971, 33435124, 11229299, 5313014556)
  | 2 => (250971, 33435124, 11229299, 5313014556)
  | _ => (250971, 33435124, 11229299, 5313014556)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 6) (b.w - 6) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_233_69_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_233_69_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_233_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 6 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 6 6 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p6

namespace p7
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 268865⟩
  | _ => ⟨239, 75, 34, 3200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 207, 5, 909691, 1345111, 31688111625, 31093295259, 0⟩, ⟨1, 212, 5, 1345112, 1633179, 0, 0, 0⟩, ⟨2, 211, 5, 1633180, 1978084, 0, 0, 0⟩, ⟨0, 208, 4, 1978085, 2379734, 0, 0, 0⟩, ⟨0, 205, 2, 2379735, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (249713, 33142010, 11171686, 5244718994)
  | 1 => (249713, 33142010, 11171686, 5244718994)
  | 2 => (249713, 33142010, 11171686, 5244718994)
  | _ => (249713, 33142010, 11171686, 5244718994)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 7) (b.w - 6) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_232_69_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_232_69_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_232_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 7 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 7 6 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p7

namespace p8
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 119668⟩
  | 2 => ⟨239, 75, 34, 3200000, 53362⟩
  | 3 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 209, 5, 1040762, 1486241, 7534511625, 6942691815, 0⟩, ⟨1, 207, 5, 1486242, 1792527, 0, 0, 0⟩, ⟨2, 215, 5, 1792528, 2124323, 0, 0, 0⟩, ⟨3, 211, 4, 2124324, 2533631, 0, 0, 0⟩, ⟨3, 206, 2, 2533632, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (248455, 32850154, 11114073, 5177008402)
  | 1 => (248455, 32850154, 11114073, 5177008402)
  | 2 => (248455, 32850154, 11114073, 5177008402)
  | 3 => (248455, 32850154, 11114073, 5177008402)
  | _ => (248455, 32850154, 11114073, 5177008402)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 8) (b.w - 6) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_231_69_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_231_69_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_231_69_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_231_69_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2031 2600 5573316 (323, 109, 54, 4200000) 8 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 8 6 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p8

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 271, 6, 1171833, 1634598, 45254173412, 43888203205, 0⟩, ⟨1, 211, 4, 1634599, 1952350, 48360800579, 48037430581, 0⟩, ⟨2, 220, 4, 1952351, 2307831, 36210371750, 35877064048, 0⟩, ⟨1, 216, 4, 2307832, 2768747, 0, 0, 0⟩, ⟨1, 208, 2, 2768748, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_87_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_87_42)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_87_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_87_42)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_87_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (491533, 81882277, 27759510, 16250746577)
  | 1 => (247197, 32559556, 11056460, 5109880264)
  | 2 => (247197, 32559556, 11056460, 5109880264)
  | _ => (491533, 81882277, 27759510, 16250746577)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_291_87_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_230_69_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_230_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 9 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 9 6 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 276, 6, 1302904, 1713101, 946973412, 0, 0⟩, ⟨1, 202, 4, 1713102, 2031196, 35050733222, 34573676692, 0⟩, ⟨2, 222, 4, 2031197, 2382430, 12827983229, 12502133569, 0⟩, ⟨1, 218, 4, 2382431, 2847274, 0, 0, 0⟩, ⟨1, 209, 2, 2847275, 5573316, 207980455261, 207718298662, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_87_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_87_42)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_87_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_87_42)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_87_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (489555, 81306679, 27645173, 16083247559)
  | 1 => (245939, 32270216, 10998847, 5043332064)
  | 2 => (245939, 32270216, 10998847, 5043332064)
  | _ => (489555, 81306679, 27645173, 16083247559)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 6) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_290_87_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_229_69_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_229_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 10 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 6 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 250, 5, 1433975, 1822621, 36400340941, 35734468721, 0⟩, ⟨1, 205, 4, 1822622, 2114073, 14351259120, 14055349215, 0⟩, ⟨2, 217, 4, 2114074, 2443175, 5148012218, 4834623991, 0⟩, ⟨1, 219, 4, 2443176, 2892425, 0, 0, 0⟩, ⟨2, 198, 2, 2892426, 4529724, 164082080649, 163825370192, 0⟩, ⟨2, 250, 3, 4529725, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_82_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_82_42)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_82_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_82_42)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_82_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (411012, 64269723, 21883463, 11969461035)
  | 1 => (244681, 31982134, 10941234, 4977361286)
  | 2 => (244681, 31982134, 10941234, 4977361286)
  | _ => (411012, 64269723, 21883463, 11969461035)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 6) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_273_82_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_228_69_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_228_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 11 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 6 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 268848⟩
  | 3 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 260, 5, 1565046, 1999136, 33133561080, 32158732344, 0⟩, ⟨1, 221, 4, 1999137, 2311201, 11039188996, 10715850758, 0⟩, ⟨1, 226, 4, 2311202, 2679538, 0, 0, 0⟩, ⟨2, 226, 4, 2679539, 3173217, 0, 0, 0⟩, ⟨3, 212, 2, 3173218, 5573316, 199577188735, 199389156434, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_284_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_82_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_82_42)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_82_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_82_42)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_82_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (409248, 63788151, 21787318, 11837991879)
  | 1 => (243423, 31695310, 10883621, 4911965414)
  | 2 => (243423, 31695310, 10883621, 4911965414)
  | 3 => (243423, 31695310, 10883621, 4911965414)
  | _ => (409248, 63788151, 21787318, 11837991879)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_272_82_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_227_69_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_227_69_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_227_69_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2031 2600 5573316 (323, 109, 54, 4200000) 12 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 6 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 268891⟩
  | 3 => ⟨239, 75, 34, 3200000, 268800⟩
  | _ => ⟨323, 109, 54, 4200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 297, 6, 1696117, 2131387, 108833819640, 106846328862, 0⟩, ⟨1, 217, 4, 2131388, 2449449, 5093612218, 4780230740, 0⟩, ⟨2, 219, 4, 2449450, 2853681, 0, 0, 0⟩, ⟨3, 232, 4, 2853682, 3339322, 0, 0, 0⟩, ⟨1, 210, 2, 3339323, 5573316, 154469558663, 154214040759, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_103_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_103_53)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_103_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_103_53)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_103_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (715182, 128636300, 47724274, 27314166178)
  | 1 => (242165, 31409744, 10826008, 4847141932)
  | 2 => (242165, 31409744, 10826008, 4847141932)
  | 3 => (242165, 31409744, 10826008, 4847141932)
  | _ => (715182, 128636300, 47724274, 27314166178)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 6) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_310_103_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_226_69_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_226_69_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_226_69_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2031 2600 5573316 (323, 109, 54, 4200000) 13 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 6 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 268899⟩
  | 3 => ⟨239, 75, 34, 3200000, 268886⟩
  | 4 => ⟨239, 75, 34, 3200000, 268650⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 302, 6, 1827188, 2160725, 26557387454, 25200096064, 0⟩, ⟨1, 218, 4, 2160726, 2466469, 0, 0, 0⟩, ⟨2, 219, 4, 2466470, 2842862, 0, 0, 0⟩, ⟨3, 228, 4, 2842863, 3294264, 0, 0, 0⟩, ⟨1, 234, 3, 3294265, 4071672, 34108176665, 33856481047, 0⟩, ⟨4, 243, 3, 4071673, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_103_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_103_53)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_103_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_103_53)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_103_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (712426, 127781940, 47535488, 27049314578)
  | 1 => (240907, 31125436, 10768395, 4782888324)
  | 2 => (240907, 31125436, 10768395, 4782888324)
  | 3 => (240907, 31125436, 10768395, 4782888324)
  | 4 => (240907, 31125436, 10768395, 4782888324)
  | _ => (712426, 127781940, 47535488, 27049314578)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_309_103_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_225_69_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_225_69_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_225_69_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_225_69_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 2031 2600 5573316 (323, 109, 54, 4200000) 14 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 6 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 179345⟩
  | 3 => ⟨239, 75, 34, 3200000, 268963⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 272, 5, 1958259, 2365286, 58269883700, 57129024708, 0⟩, ⟨1, 228, 4, 2365287, 2704640, 0, 0, 0⟩, ⟨2, 226, 4, 2704641, 3128142, 0, 0, 0⟩, ⟨3, 231, 4, 3128143, 3686666, 0, 0, 0⟩, ⟨1, 213, 2, 3686667, 5573316, 149241203193, 149065155528, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_300_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_87_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_87_42)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_87_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_87_42)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_87_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (479665, 78458359, 27073488, 15262911619)
  | 1 => (239649, 30842386, 10710782, 4719202074)
  | 2 => (239649, 30842386, 10710782, 4719202074)
  | 3 => (239649, 30842386, 10710782, 4719202074)
  | _ => (479665, 78458359, 27073488, 15262911619)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_285_87_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_224_69_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_224_69_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_224_69_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2031 2600 5573316 (323, 109, 54, 4200000) 15 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 6 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 7299⟩
  | 2 => ⟨239, 75, 34, 3200000, 7298⟩
  | 3 => ⟨239, 75, 34, 3200000, 35706⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 221, 4, 2089330, 2504359, 4014809300, 3541603165, 0⟩, ⟨1, 219, 4, 2504360, 2818457, 0, 0, 0⟩, ⟨2, 228, 4, 2818458, 3228899, 0, 0, 0⟩, ⟨3, 228, 4, 3228900, 3802005, 0, 0, 0⟩, ⟨0, 218, 2, 3802006, 5573316, 145557994494, 145378950273, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (238391, 30560594, 10653169, 4656080666)
  | 1 => (238391, 30560594, 10653169, 4656080666)
  | 2 => (238391, 30560594, 10653169, 4656080666)
  | 3 => (238391, 30560594, 10653169, 4656080666)
  | _ => (238391, 30560594, 10653169, 4656080666)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 6) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_223_69_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_223_69_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_223_69_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_223_69_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2031 2600 5573316 (323, 109, 54, 4200000) 16 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 16 6 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 293, 5, 2220401, 2620855, 76608859730, 75670267963, 0⟩, ⟨1, 211, 3, 2620856, 2964977, 74629824515, 74392098136, 0⟩, ⟨2, 220, 3, 2964978, 3413302, 48591411349, 48351688457, 0⟩, ⟨2, 233, 3, 3413303, 4000593, 8872993911, 8631275697, 0⟩, ⟨2, 218, 2, 4000594, 5573316, 127862000286, 127687450899, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_94_46, Koala7000.Anchor25QCert.UpperLow7040.tailRank_94_46)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_94_46, Koala7000.Anchor25QCert.UpperLow7040.tailRank_94_46)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_94_46.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (557326, 92909929, 33942836, 18315245431)
  | 1 => (237133, 30280060, 10595556, 4593521584)
  | 2 => (237133, 30280060, 10595556, 4593521584)
  | _ => (557326, 92909929, 33942836, 18315245431)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 6) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_288_94_46.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_222_69_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_222_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 17 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 6 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 269587⟩
  | 4 => ⟨239, 75, 34, 3200000, 269795⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 302, 5, 2351472, 2789959, 132234223276, 131119364303, 0⟩, ⟨1, 215, 3, 2789960, 3163013, 60556220120, 60318494932, 0⟩, ⟨2, 226, 3, 3163014, 3675531, 38786598255, 38542893453, 0⟩, ⟨3, 175, 2, 3675532, 4315056, 47529314820, 47410201719, 0⟩, ⟨4, 149, 1, 4315057, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_103_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_103_53)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_103_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_103_53)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_103_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (701402, 124392060, 46780344, 26006912698)
  | 1 => (235875, 30000784, 10537943, 4531522312)
  | 2 => (235875, 30000784, 10537943, 4531522312)
  | 3 => (235875, 30000784, 10537943, 4531522312)
  | 4 => (235875, 30000784, 10537943, 4531522312)
  | _ => (701402, 124392060, 46780344, 26006912698)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 6) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_103_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_221_69_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_221_69_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_221_69_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_221_69_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 2031 2600 5573316 (323, 109, 54, 4200000) 18 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 18 6 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 302, 5, 2482543, 2853472, 130373623276, 129258940174, 0⟩, ⟨1, 217, 3, 2853473, 3225951, 64585011349, 64343304251, 0⟩, ⟨2, 227, 3, 3225952, 3738138, 18473006975, 18235284169, 0⟩, ⟨1, 227, 3, 3738139, 4370921, 0, 0, 0⟩, ⟨1, 223, 2, 4370922, 5573316, 106505197386, 106332146277, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_103_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_103_53)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_103_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_103_53)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_103_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (698646, 123551480, 46591558, 25750535798)
  | 1 => (234617, 29722766, 10480330, 4470080334)
  | 2 => (234617, 29722766, 10480330, 4470080334)
  | _ => (698646, 123551480, 46591558, 25750535798)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 6) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_304_103_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_220_69_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_220_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 19 6 1 bonds = true :=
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
private def bonds : List AQInterval := [⟨0, 313, 5, 2613614, 2922740, 87508334021, 86362268466, 0⟩, ⟨1, 219, 3, 2922741, 3275195, 46457015731, 46219297292, 0⟩, ⟨2, 228, 3, 3275196, 3781949, 20517802610, 20278093216, 0⟩, ⟨1, 227, 3, 3781950, 4409509, 0, 0, 0⟩, ⟨2, 225, 2, 4409510, 5573316, 112162791610, 111986745533, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_103_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_103_53)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_103_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_103_53)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_103_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (695890, 122713656, 46402772, 25495837302)
  | 1 => (233359, 29446006, 10422717, 4409193134)
  | 2 => (233359, 29446006, 10422717, 4409193134)
  | _ => (695890, 122713656, 46402772, 25495837302)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 6) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_303_103_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_219_69_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_219_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 20 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 6 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 269097⟩
  | 3 => ⟨239, 75, 34, 3200000, 269027⟩
  | _ => ⟨323, 109, 54, 4200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 318, 5, 2744685, 3127782, 18057134021, 16917633258, 0⟩, ⟨1, 224, 3, 3127783, 3570369, 34409006975, 34169307109, 0⟩, ⟨1, 236, 3, 3570370, 4093725, 14924180955, 14676568482, 0⟩, ⟨2, 201, 2, 4093726, 4893519, 82089250140, 81940171479, 0⟩, ⟨3, 213, 2, 4893520, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_103_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_103_53)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_103_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_103_53)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_103_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (693134, 121878588, 46213986, 25242811698)
  | 1 => (232101, 29170504, 10365104, 4348858196)
  | 2 => (232101, 29170504, 10365104, 4348858196)
  | 3 => (232101, 29170504, 10365104, 4348858196)
  | _ => (693134, 121878588, 46213986, 25242811698)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 6) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_302_103_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_218_69_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_218_69_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_218_69_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2031 2600 5573316 (323, 109, 54, 4200000) 21 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 6 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 269605⟩
  | 3 => ⟨239, 75, 34, 3200000, 269080⟩
  | 4 => ⟨239, 75, 34, 3200000, 269085⟩
  | _ => ⟨323, 109, 54, 4200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 321, 5, 2875756, 3264558, 0, 0, 0⟩, ⟨1, 228, 3, 3264559, 3745466, 20335402610, 20095715845, 0⟩, ⟨2, 175, 2, 3745467, 4293863, 47529314820, 47410201719, 0⟩, ⟨3, 204, 2, 4293864, 5207423, 72681247200, 72532168539, 0⟩, ⟨4, 214, 2, 5207424, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_103_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_103_53)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_103_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_103_53)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_103_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (690378, 121046276, 46025200, 24991453474)
  | 1 => (230843, 28896260, 10307491, 4289073004)
  | 2 => (230843, 28896260, 10307491, 4289073004)
  | 3 => (230843, 28896260, 10307491, 4289073004)
  | 4 => (230843, 28896260, 10307491, 4289073004)
  | _ => (690378, 121046276, 46025200, 24991453474)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 6) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_301_103_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_217_69_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_217_69_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_217_69_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_217_69_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 2031 2600 5573316 (323, 109, 54, 4200000) 22 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 6 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 268921⟩
  | 3 => ⟨239, 75, 34, 3200000, 269075⟩
  | 4 => ⟨239, 75, 34, 3200000, 269086⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 288, 4, 3006827, 3319037, 86305621225, 85668140063, 0⟩, ⟨1, 230, 3, 3319038, 3820792, 24178593911, 23934976846, 0⟩, ⟨2, 227, 3, 3820793, 4364316, 0, 0, 0⟩, ⟨3, 205, 2, 4364317, 5301034, 57935650140, 57789568035, 0⟩, ⟨4, 215, 2, 5301035, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_300_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_87_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_87_42)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_87_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_87_42)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_87_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (463841, 74003903, 26158792, 14008899179)
  | 1 => (229585, 28623274, 10249878, 4229835042)
  | 2 => (229585, 28623274, 10249878, 4229835042)
  | 3 => (229585, 28623274, 10249878, 4229835042)
  | 4 => (229585, 28623274, 10249878, 4229835042)
  | _ => (463841, 74003903, 26158792, 14008899179)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 6) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_277_87_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_216_69_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_216_69_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_216_69_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_216_69_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 2031 2600 5573316 (323, 109, 54, 4200000) 23 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 6 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 269107⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 298, 4, 3137898, 3608818, 117383752584, 116635765281, 0⟩, ⟨1, 235, 3, 3608819, 4129264, 0, 0, 0⟩, ⟨2, 201, 2, 4129265, 4884241, 64674856020, 64530272193, 0⟩, ⟨1, 230, 2, 4884242, 5573316, 73084394494, 72914341529, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_94_46, Koala7000.Anchor25QCert.UpperLow7040.tailRank_94_46)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_94_46, Koala7000.Anchor25QCert.UpperLow7040.tailRank_94_46)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_94_46.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (541205, 88315444, 32935438, 17005752722)
  | 1 => (228327, 28351546, 10192265, 4171141794)
  | 2 => (228327, 28351546, 10192265, 4171141794)
  | _ => (541205, 88315444, 32935438, 17005752722)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_281_94_46.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_215_69_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_215_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 24 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 6 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 179441⟩
  | 2 => ⟨239, 75, 34, 3200000, 269099⟩
  | 3 => ⟨239, 75, 34, 3200000, 269037⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 229, 3, 3268969, 3822103, 21717798255, 21476211051, 0⟩, ⟨1, 202, 2, 3822104, 4277689, 102172441320, 102017369547, 0⟩, ⟨2, 203, 2, 4277690, 5112610, 70012450140, 69864869757, 0⟩, ⟨3, 215, 2, 5112611, 5573316, 14966044260, 14822958711, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (227069, 28081076, 10134652, 4112990744)
  | 1 => (227069, 28081076, 10134652, 4112990744)
  | 2 => (227069, 28081076, 10134652, 4112990744)
  | 3 => (227069, 28081076, 10134652, 4112990744)
  | _ => (227069, 28081076, 10134652, 4112990744)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 6) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_214_69_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_214_69_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_214_69_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_214_69_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2031 2600 5573316 (323, 109, 54, 4200000) 25 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 6 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p25

namespace p26
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 268922⟩
  | 2 => ⟨239, 75, 34, 3200000, 269073⟩
  | 3 => ⟨239, 75, 34, 3200000, 269133⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 231, 3, 3400040, 4003407, 25071389579, 24825941947, 0⟩, ⟨1, 230, 3, 4003408, 4534330, 0, 0, 0⟩, ⟨2, 207, 2, 4534331, 5483922, 45858850140, 45714266313, 0⟩, ⟨3, 215, 2, 5483923, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (225811, 27811864, 10077039, 4055379376)
  | 1 => (225811, 27811864, 10077039, 4055379376)
  | 2 => (225811, 27811864, 10077039, 4055379376)
  | 3 => (225811, 27811864, 10077039, 4055379376)
  | _ => (225811, 27811864, 10077039, 4055379376)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 26) (b.w - 6) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_213_69_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_213_69_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_213_69_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_213_69_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2031 2600 5573316 (323, 109, 54, 4200000) 26 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 26 6 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p26

namespace p27
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 119669⟩
  | 2 => ⟨239, 75, 34, 3200000, 179411⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 234, 3, 3531111, 4151695, 8968989579, 8725539651, 0⟩, ⟨1, 235, 3, 4151696, 4698419, 0, 0, 0⟩, ⟨2, 240, 3, 4698420, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (224553, 27543910, 10019426, 3998305174)
  | 1 => (224553, 27543910, 10019426, 3998305174)
  | 2 => (224553, 27543910, 10019426, 3998305174)
  | _ => (224553, 27543910, 10019426, 3998305174)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 27) (b.w - 6) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_212_69_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_212_69_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_212_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 27 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 27 6 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p27

namespace p28
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 16029⟩
  | 2 => ⟨239, 75, 34, 3200000, 16042⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 238, 3, 3662182, 4230417, 0, 0, 0⟩, ⟨1, 237, 3, 4230418, 4819553, 0, 0, 0⟩, ⟨2, 237, 3, 4819554, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (223295, 27277214, 9961813, 3941765622)
  | 1 => (223295, 27277214, 9961813, 3941765622)
  | 2 => (223295, 27277214, 9961813, 3941765622)
  | _ => (223295, 27277214, 9961813, 3941765622)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 28) (b.w - 6) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_211_69_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_211_69_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_211_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 28 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 28 6 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p28

namespace p29
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 316, 4, 3793253, 4204778, 5470432874, 4609566561, 0⟩, ⟨1, 213, 2, 4204779, 4729867, 96700420744, 96537859169, 0⟩, ⟨1, 226, 2, 4729868, 5573316, 79375600286, 79207066243, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_103_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_103_53)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_103_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_103_53)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_103_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (671086, 115297260, 44703698, 23278169538)
  | 1 => (222037, 27011776, 9904200, 3885758204)
  | _ => (671086, 115297260, 44703698, 23278169538)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 29) (b.w - 6) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_294_103_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_210_69_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 29 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 29 6 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p29

namespace p30
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 314, 4, 3924324, 4149164, 0, 0, 0⟩, ⟨0, 290, 3, 4149165, 4470591, 279950026637, 278934962999, 0⟩, ⟨1, 220, 2, 4470592, 5198105, 97910006106, 97741483179, 0⟩, ⟨1, 234, 2, 5198106, 5573316, 48764394494, 48597358729, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_103_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_103_53)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_103_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_103_53)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_103_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (668330, 114486996, 44514912, 23039951922)
  | 1 => (220779, 26747596, 9846587, 3830280404)
  | _ => (668330, 114486996, 44514912, 23039951922)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 30) (b.w - 6) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_293_103_53.symm
  | 1, _ => groupStats_209_69_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 30 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 30 6 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p30

namespace p31
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 179509⟩
  | 2 => ⟨239, 75, 34, 3200000, 269030⟩
  | _ => ⟨323, 109, 54, 4200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 319, 4, 4055395, 4403382, 0, 0, 0⟩, ⟨1, 204, 2, 4403383, 5171608, 55266853080, 55122269253, 0⟩, ⟨2, 216, 2, 5171609, 5573316, 17634841320, 17490257493, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_103_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_103_53)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_103_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_103_53)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_103_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (665574, 113679488, 44326126, 22803352078)
  | 1 => (219521, 26484674, 9788974, 3775329706)
  | 2 => (219521, 26484674, 9788974, 3775329706)
  | _ => (665574, 113679488, 44326126, 22803352078)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 31) (b.w - 6) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_292_103_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_208_69_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_208_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 31 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 31 6 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | 1 => ⟨239, 75, 34, 3200000, 269060⟩
  | 2 => ⟨239, 75, 34, 3200000, 269126⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 200, 2, 4186466, 4662594, 51964490778, 51835282761, 0⟩, ⟨1, 209, 2, 4662595, 5549064, 33782050140, 33638964591, 0⟩, ⟨2, 216, 2, 5549065, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_31)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_31)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (230256, 28116160, 10490000, 4050029200)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (230256, 28116160, 10490000, 4050029200)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_210_71_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_30.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (163494, 17102886, 6829610, 2096802924)
  | 1 => (218263, 26223010, 9731361, 3720903594)
  | 2 => (218263, 26223010, 9731361, 3720903594)
  | _ => (163494, 17102886, 6829610, 2096802924)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 32) (b.w - 6) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_178_65_30.symm
  | 1, _ => groupStats_207_69_33.symm
  | 2, _ => groupStats_207_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 32 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 32 6 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p32

namespace p33
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | 1 => ⟨239, 75, 34, 3200000, 269031⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 204, 2, 4317537, 4997728, 45308485711, 45178091855, 0⟩, ⟨1, 214, 2, 4997729, 5573316, 29711641320, 29565559215, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_30.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (162378, 16904238, 6781560, 2061443580)
  | 1 => (217005, 25962604, 9673748, 3666999552)
  | _ => (162378, 16904238, 6781560, 2061443580)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 33) (b.w - 6) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_177_65_30.symm
  | 1, _ => groupStats_206_69_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 33 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 33 6 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p33

namespace p34
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 53229⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 53229⟩
private def bonds : List AQInterval := [⟨0, 293, 3, 4448608, 4823770, 243737070836, 243106953627, 0⟩, ⟨1, 225, 2, 4823771, 5431003, 76076403193, 75909432536, 0⟩, ⟨1, 237, 2, 5431004, 5573316, 39010791610, 38843820953, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_103_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_103_53)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_103_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_103_53)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_103_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (657306, 111273500, 43759768, 22103204058)
  | 1 => (215747, 25703456, 9616135, 3613615064)
  | _ => (657306, 111273500, 43759768, 22103204058)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 34) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_289_103_53.symm
  | 1, _ => groupStats_205_69_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 34 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 34 6 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p34

namespace p35
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 119210⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 119210⟩
private def bonds : List AQInterval := [⟨0, 297, 3, 4579679, 5071635, 204706461624, 204076376572, 0⟩, ⟨1, 231, 2, 5071636, 5573316, 57282797386, 57115852931, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_103_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_103_53)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_103_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_103_53)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_103_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (654550, 110477016, 43570982, 21873020182)
  | 1 => (214489, 25445566, 9558522, 3560747614)
  | _ => (654550, 110477016, 43570982, 21873020182)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 35) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_288_103_53.symm
  | 1, _ => groupStats_204_69_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 35 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 35 6 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p35

namespace p36
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 301, 3, 4710750, 5278691, 7686453069, 6697124821, 0⟩, ⟨1, 234, 2, 5278692, 5573316, 47778794494, 47611881005, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_103_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_103_53)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_103_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_103_53)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_103_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (651794, 109683288, 43382196, 21644426518)
  | 1 => (213231, 25188934, 9500909, 3508394686)
  | _ => (651794, 109683288, 43382196, 21644426518)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 36) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_287_103_53.symm
  | 1, _ => groupStats_203_69_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 36 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 36 6 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p36

namespace p37
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 7389⟩
  | _ => ⟨323, 109, 54, 4200000, 7389⟩
private def bonds : List AQInterval := [⟨0, 290, 3, 4841821, 5573316, 15773781660, 15209209548, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_103_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_103_53)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_103_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_103_53)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_103_53.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (649038, 108892316, 43193410, 21417417554)
  | _ => (649038, 108892316, 43193410, 21417417554)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 37) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_286_103_53.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 37 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 37 6 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p37

namespace p38
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 881⟩
  | _ => ⟨239, 75, 34, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 225, 2, 4972892, 5573316, 56984322763, 56740899122, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (210715, 24679444, 9385683, 3405222332)
  | _ => (210715, 24679444, 9385683, 3405222332)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 38) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_201_69_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 38 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 38 6 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p38

namespace p39
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 23898⟩
  | _ => ⟨239, 75, 34, 3200000, 23898⟩
private def bonds : List AQInterval := [⟨0, 218, 2, 5103963, 5573316, 22959635440, 22812056645, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (209457, 24426586, 9328070, 3354397874)
  | _ => (209457, 24426586, 9328070, 3354397874)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 39) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_200_69_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 39 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 39 6 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p39

namespace p40
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 23901⟩
  | _ => ⟨239, 75, 34, 3200000, 23901⟩
private def bonds : List AQInterval := [⟨0, 218, 2, 5235034, 5573316, 5558041320, 5414955771, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (208199, 24174986, 9270457, 3304077874)
  | _ => (208199, 24174986, 9270457, 3304077874)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 40) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_199_69_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 40 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 40 6 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p40

namespace p41
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 35697⟩
  | _ => ⟨239, 75, 34, 3200000, 35697⟩
private def bonds : List AQInterval := [⟨0, 219, 2, 5366105, 5573316, 8214038380, 8069456141, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (206941, 23924644, 9212844, 3254259816)
  | _ => (206941, 23924644, 9212844, 3254259816)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 41) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_198_69_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 41 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 41 6 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p41

theorem choose (d : Nat) (hd : 6 - 1 ≤ d) (hdHi : d ≤ 41)
    (hLive : lamStartExact d 6 2031 2600 ≤ 5573316) (hReg : Regular d 6 1) : HasBook d 6 1 := by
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

end R6H1

end Koala7000.Anchor25QCert.RegularTail7040

end BundlePiece0

section BundlePiece1

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularTail7040

namespace R6H2

namespace p4
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 257, 7, 516478, 1017843, 17871202314, 16281903330, 0⟩, ⟨1, 200, 5, 1017844, 1313367, 16136604361, 15739333607, 0⟩, ⟨2, 202, 5, 1313368, 1639243, 0, 0, 0⟩, ⟨2, 190, 3, 1639244, 2379900, 112326438819, 111957972284, 0⟩, ⟨2, 227, 2, 2379901, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_87_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_87_41)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_87_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_87_41)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_87_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (500409, 84617813, 28244503, 17070970063)
  | 1 => (252681, 33916520, 11290125, 5434008778)
  | 2 => (252681, 33916520, 11290125, 5434008778)
  | _ => (500409, 84617813, 28244503, 17070970063)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 4) (b.w - 6) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_296_87_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_235_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_235_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 4 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 4 6 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p4

namespace p5
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 268878⟩
  | 3 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 242, 6, 647549, 1133805, 48933073296, 47761458012, 0⟩, ⟨1, 205, 5, 1133806, 1438104, 0, 0, 0⟩, ⟨2, 205, 5, 1438105, 1782365, 0, 0, 0⟩, ⟨3, 205, 4, 1782366, 2291254, 0, 0, 0⟩, ⟨3, 202, 2, 2291255, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_284_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_82_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_82_41)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_82_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_82_41)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_82_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (421596, 67196199, 22460333, 12778662519)
  | 1 => (251427, 33621830, 11232782, 5364756628)
  | 2 => (251427, 33621830, 11232782, 5364756628)
  | 3 => (251427, 33621830, 11232782, 5364756628)
  | _ => (421596, 67196199, 22460333, 12778662519)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 5) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_279_82_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_234_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_234_69_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_234_69_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2031 2600 5573316 (323, 109, 54, 4200000) 5 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 5 6 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p5

namespace p6
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 268856⟩
  | _ => ⟨239, 75, 34, 3200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 202, 5, 778620, 1278855, 40520111625, 39924199539, 0⟩, ⟨1, 210, 5, 1278856, 1582925, 0, 0, 0⟩, ⟨2, 210, 5, 1582926, 1947964, 0, 0, 0⟩, ⟨0, 208, 4, 1947965, 2449641, 0, 0, 0⟩, ⟨0, 203, 2, 2449642, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (250173, 33328394, 11175439, 5296092604)
  | 1 => (250173, 33328394, 11175439, 5296092604)
  | 2 => (250173, 33328394, 11175439, 5296092604)
  | _ => (250173, 33328394, 11175439, 5296092604)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 6) (b.w - 6) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_233_69_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_233_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_233_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 6 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 6 6 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p6

namespace p7
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 179341⟩
  | 3 => ⟨239, 75, 34, 3200000, 269035⟩
  | _ => ⟨239, 75, 34, 3200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 207, 5, 909691, 1345111, 16443311625, 15850386567, 0⟩, ⟨1, 212, 5, 1345112, 1618499, 0, 0, 0⟩, ⟨2, 211, 5, 1618500, 1970014, 0, 0, 0⟩, ⟨3, 213, 5, 1970015, 2364728, 0, 0, 0⟩, ⟨1, 195, 2, 2364729, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (248919, 33036212, 11118096, 5228014198)
  | 1 => (248919, 33036212, 11118096, 5228014198)
  | 2 => (248919, 33036212, 11118096, 5228014198)
  | 3 => (248919, 33036212, 11118096, 5228014198)
  | _ => (248919, 33036212, 11118096, 5228014198)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 7) (b.w - 6) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_232_69_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_232_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_232_69_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_232_69_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2031 2600 5573316 (323, 109, 54, 4200000) 7 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 7 6 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p7

namespace p8
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 267, 6, 1040762, 1507873, 67206173412, 65837479785, 0⟩, ⟨1, 207, 4, 1507874, 1816032, 60136800579, 59811969621, 0⟩, ⟨2, 216, 4, 1816033, 2160891, 21551194780, 21228848645, 0⟩, ⟨1, 213, 4, 2160892, 2606676, 0, 0, 0⟩, ⟨1, 206, 2, 2606677, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_87_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_87_41)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_87_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_87_41)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_87_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (492513, 82292441, 27788523, 16386138139)
  | 1 => (247665, 32745284, 11060753, 5160518902)
  | 2 => (247665, 32745284, 11060753, 5160518902)
  | _ => (492513, 82292441, 27788523, 16386138139)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 8) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_292_87_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_231_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_231_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 8 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 8 6 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p8

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 272, 6, 1171833, 1642451, 22988573412, 21625365531, 0⟩, ⟨1, 212, 4, 1642452, 1970124, 41522394780, 41197570968, 0⟩, ⟨2, 221, 4, 1970125, 2330491, 3007188996, 2684847228, 0⟩, ⟨1, 217, 4, 2330492, 2806313, 0, 0, 0⟩, ⟨1, 208, 2, 2806314, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_87_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_87_41)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_87_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_87_41)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_87_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (490539, 81716033, 27674528, 16217827003)
  | 1 => (246411, 32455610, 11003410, 5093604208)
  | 2 => (246411, 32455610, 11003410, 5093604208)
  | _ => (490539, 81716033, 27674528, 16217827003)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_291_87_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_230_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_230_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 9 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 9 6 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 273, 6, 1302904, 1641829, 0, 0, 0⟩, ⟨1, 200, 4, 1641830, 1960956, 22245675955, 21770208053, 0⟩, ⟨2, 220, 4, 1960957, 2299695, 27471171750, 27138948255, 0⟩, ⟨1, 216, 4, 2299696, 2727413, 0, 0, 0⟩, ⟨2, 196, 2, 2727414, 4405549, 164541720866, 164284953385, 0⟩, ⟨2, 266, 3, 4405550, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_87_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_87_41)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_87_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_87_41)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_87_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (488565, 81141599, 27560533, 16050666709)
  | 1 => (245157, 32167190, 10946067, 5027267608)
  | 2 => (245157, 32167190, 10946067, 5027267608)
  | _ => (488565, 81141599, 27560533, 16050666709)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 6) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_290_87_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_229_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_229_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 10 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 6 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 268875⟩
  | 3 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 250, 5, 1433975, 1822621, 36400340941, 35734468721, 0⟩, ⟨1, 216, 4, 1822622, 2120264, 21375194780, 21052870480, 0⟩, ⟨1, 220, 4, 2120265, 2464103, 1394394780, 1074549348, 0⟩, ⟨2, 220, 4, 2464104, 2927452, 0, 0, 0⟩, ⟨3, 176, 1, 2927453, 5573316, 298550219925, 298441691241, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_284_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_82_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_82_41)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_82_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_82_41)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_82_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (411012, 64269723, 21883463, 11969461035)
  | 1 => (243903, 31880024, 10888724, 4961506594)
  | 2 => (243903, 31880024, 10888724, 4961506594)
  | 3 => (243903, 31880024, 10888724, 4961506594)
  | _ => (411012, 64269723, 21883463, 11969461035)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 6) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_273_82_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_228_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_228_69_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_228_69_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2031 2600 5573316 (323, 109, 54, 4200000) 11 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 6 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 268846⟩
  | 3 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 260, 5, 1565046, 1999136, 33133561080, 32158732344, 0⟩, ⟨1, 221, 4, 1999137, 2312016, 2751188996, 2428878988, 0⟩, ⟨1, 226, 4, 2312017, 2676255, 0, 0, 0⟩, ⟨2, 226, 4, 2676256, 3167880, 0, 0, 0⟩, ⟨3, 212, 2, 3167881, 5573316, 194757988735, 194570554316, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_284_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_82_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_82_41)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_82_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_82_41)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_82_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (409248, 63788151, 21787318, 11837991879)
  | 1 => (242649, 31594112, 10831381, 4896318658)
  | 2 => (242649, 31594112, 10831381, 4896318658)
  | 3 => (242649, 31594112, 10831381, 4896318658)
  | _ => (409248, 63788151, 21787318, 11837991879)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_272_82_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_227_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_227_69_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_227_69_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2031 2600 5573316 (323, 109, 54, 4200000) 12 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 6 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 268887⟩
  | 3 => ⟨239, 75, 34, 3200000, 268797⟩
  | _ => ⟨323, 109, 54, 4200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 297, 6, 1696117, 2131387, 108833819640, 106846328862, 0⟩, ⟨1, 220, 4, 2131388, 2442682, 1195994780, 876173962, 0⟩, ⟨2, 219, 4, 2442683, 2848970, 0, 0, 0⟩, ⟨3, 232, 4, 2848971, 3341151, 0, 0, 0⟩, ⟨1, 210, 2, 3341152, 5573316, 147704177605, 147449499032, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_103_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_103_52)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_103_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_103_52)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_103_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (715182, 128636300, 47724274, 27314166178)
  | 1 => (241395, 31309454, 10774038, 4831701292)
  | 2 => (241395, 31309454, 10774038, 4831701292)
  | 3 => (241395, 31309454, 10774038, 4831701292)
  | _ => (715182, 128636300, 47724274, 27314166178)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 6) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_310_103_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_226_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_226_69_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_226_69_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2031 2600 5573316 (323, 109, 54, 4200000) 13 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 6 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 268883⟩
  | 2 => ⟨239, 75, 34, 3200000, 16026⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 217, 4, 1827188, 2201641, 22223188996, 21898463243, 0⟩, ⟨0, 223, 4, 2201642, 2522971, 0, 0, 0⟩, ⟨1, 221, 4, 2522972, 2921672, 0, 0, 0⟩, ⟨2, 234, 4, 2921673, 3431443, 0, 0, 0⟩, ⟨0, 194, 1, 3431444, 5573316, 324598197969, 324477721173, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (240141, 31026050, 10716695, 4767651988)
  | 1 => (240141, 31026050, 10716695, 4767651988)
  | 2 => (240141, 31026050, 10716695, 4767651988)
  | _ => (240141, 31026050, 10716695, 4767651988)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 6) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_225_69_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_225_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_225_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 14 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 6 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 79882⟩
  | 2 => ⟨239, 75, 34, 3200000, 23898⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 218, 4, 1958259, 2374296, 11950809300, 11476618605, 0⟩, ⟨0, 222, 4, 2374297, 2705649, 0, 0, 0⟩, ⟨1, 226, 4, 2705650, 3129511, 0, 0, 0⟩, ⟨2, 231, 4, 3129512, 3691354, 0, 0, 0⟩, ⟨0, 213, 2, 3691355, 5573316, 144729203193, 144553715298, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (238887, 30743900, 10659352, 4704168238)
  | 1 => (238887, 30743900, 10659352, 4704168238)
  | 2 => (238887, 30743900, 10659352, 4704168238)
  | _ => (238887, 30743900, 10659352, 4704168238)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 6) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_224_69_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_224_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_224_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 15 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 6 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 277, 5, 2089330, 2492842, 12566828159, 11431639203, 0⟩, ⟨1, 207, 3, 2492843, 2810932, 82620228915, 82383258027, 0⟩, ⟨1, 216, 3, 2810933, 3228899, 56479415731, 56240453888, 0⟩, ⟨2, 228, 3, 3228900, 3807186, 14492202610, 14253240767, 0⟩, ⟨2, 218, 2, 3807187, 5573316, 140969194494, 140790719571, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_87_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_87_41)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_87_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_87_41)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_87_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (476721, 77736449, 26876563, 15071651539)
  | 1 => (237633, 30463004, 10602009, 4641247534)
  | 2 => (237633, 30463004, 10602009, 4641247534)
  | _ => (476721, 77736449, 26876563, 15071651539)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 6) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_284_87_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_223_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_223_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 16 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 16 6 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 269601⟩
  | 4 => ⟨239, 75, 34, 3200000, 269739⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 293, 5, 2220401, 2636715, 66730459730, 65793093502, 0⟩, ⟨1, 211, 3, 2636716, 2995210, 68537024515, 68300054024, 0⟩, ⟨2, 221, 3, 2995211, 3462108, 44482606975, 44241657353, 0⟩, ⟨3, 172, 2, 3462109, 4061889, 53884517760, 53765783397, 0⟩, ⟨4, 150, 1, 4061890, 5573316, 144211066965, 144140360868, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_94_45, Koala7000.Anchor25QCert.UpperLow7040.tailRank_94_45)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_94_45, Koala7000.Anchor25QCert.UpperLow7040.tailRank_94_45)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_94_45.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (556600, 92788325, 33875320, 18291333625)
  | 1 => (236379, 30183362, 10544666, 4578887368)
  | 2 => (236379, 30183362, 10544666, 4578887368)
  | 3 => (236379, 30183362, 10544666, 4578887368)
  | 4 => (236379, 30183362, 10544666, 4578887368)
  | _ => (556600, 92788325, 33875320, 18291333625)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 6) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_288_94_45.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_222_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_222_69_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_222_69_32.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_222_69_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 2031 2600 5573316 (323, 109, 54, 4200000) 17 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 6 2 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 302, 5, 2351472, 2790069, 132234223276, 131119364303, 0⟩, ⟨1, 215, 3, 2790070, 3163013, 54463420120, 54226450820, 0⟩, ⟨2, 226, 3, 3163014, 3679367, 32540198255, 32297268397, 0⟩, ⟨1, 226, 3, 3679368, 4315922, 0, 0, 0⟩, ⟨1, 221, 2, 4315923, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_103_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_103_52)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_103_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_103_52)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_103_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (701402, 124392060, 46780344, 26006912698)
  | 1 => (235125, 29904974, 10487323, 4517085232)
  | 2 => (235125, 29904974, 10487323, 4517085232)
  | _ => (701402, 124392060, 46780344, 26006912698)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 6) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_103_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_221_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_221_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 18 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 18 6 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 269600⟩
  | 4 => ⟨239, 75, 34, 3200000, 269186⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 300, 5, 2482543, 2788356, 121284853339, 120182964356, 0⟩, ⟨1, 215, 3, 2788357, 3147746, 54444220120, 54207253202, 0⟩, ⟨2, 225, 3, 3147747, 3637632, 30425002610, 30184064104, 0⟩, ⟨3, 174, 2, 3637633, 4225426, 41846117760, 41728876911, 0⟩, ⟨4, 175, 1, 4225427, 5573316, 215798231685, 215704638141, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_103_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_103_52)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_103_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_103_52)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_103_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (698646, 123551480, 46591558, 25750535798)
  | 1 => (233871, 29627840, 10429980, 4455838618)
  | 2 => (233871, 29627840, 10429980, 4455838618)
  | 3 => (233871, 29627840, 10429980, 4455838618)
  | 4 => (233871, 29627840, 10429980, 4455838618)
  | _ => (698646, 123551480, 46591558, 25750535798)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 6) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_304_103_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_220_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_220_69_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_220_69_32.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_220_69_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 2031 2600 5573316 (323, 109, 54, 4200000) 19 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 19 6 2 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 313, 5, 2613614, 2922740, 87508334021, 86362268466, 0⟩, ⟨1, 219, 3, 2922741, 3275195, 40364215731, 40127253180, 0⟩, ⟨2, 228, 3, 3275196, 3781880, 14373802610, 14134855456, 0⟩, ⟨1, 227, 3, 3781881, 4409449, 0, 0, 0⟩, ⟨2, 225, 2, 4409450, 5573316, 107650791610, 107475305303, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_103_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_103_52)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_103_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_103_52)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_103_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (695890, 122713656, 46402772, 25495837302)
  | 1 => (232617, 29351960, 10372637, 4395145018)
  | 2 => (232617, 29351960, 10372637, 4395145018)
  | _ => (695890, 122713656, 46402772, 25495837302)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 6) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_303_103_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_219_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_219_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 20 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 6 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 269607⟩
  | 3 => ⟨239, 75, 34, 3200000, 269097⟩
  | 4 => ⟨239, 75, 34, 3200000, 269013⟩
  | _ => ⟨323, 109, 54, 4200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 318, 5, 2744685, 3127782, 18057134021, 16917633258, 0⟩, ⟨1, 224, 3, 3127783, 3573567, 28265006975, 28026069349, 0⟩, ⟨2, 173, 2, 3573568, 4091798, 56514914820, 56394686943, 0⟩, ⟨3, 201, 2, 4091799, 4926782, 78268450140, 78119845497, 0⟩, ⟨4, 214, 2, 4926783, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_103_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_103_52)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_103_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_103_52)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_103_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (693134, 121878588, 46213986, 25242811698)
  | 1 => (231363, 29077334, 10315294, 4335001924)
  | 2 => (231363, 29077334, 10315294, 4335001924)
  | 3 => (231363, 29077334, 10315294, 4335001924)
  | 4 => (231363, 29077334, 10315294, 4335001924)
  | _ => (693134, 121878588, 46213986, 25242811698)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 6) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_302_103_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_218_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_218_69_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_218_69_32.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_218_69_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 2031 2600 5573316 (323, 109, 54, 4200000) 21 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 6 2 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | 3 => ⟨239, 75, 34, 3200000, 269078⟩
  | 4 => ⟨239, 75, 34, 3200000, 269064⟩
  | _ => ⟨323, 109, 54, 4200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 321, 5, 2875756, 3264558, 0, 0, 0⟩, ⟨1, 228, 3, 3264559, 3752527, 14191402610, 13952478085, 0⟩, ⟨2, 226, 3, 3752528, 4287903, 0, 0, 0⟩, ⟨3, 204, 2, 4287904, 5216365, 68860447200, 68711842557, 0⟩, ⟨4, 215, 2, 5216366, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_103_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_103_52)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_103_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_103_52)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_103_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (690378, 121046276, 46025200, 24991453474)
  | 1 => (230109, 28803962, 10257951, 4275406828)
  | 2 => (230109, 28803962, 10257951, 4275406828)
  | 3 => (230109, 28803962, 10257951, 4275406828)
  | 4 => (230109, 28803962, 10257951, 4275406828)
  | _ => (690378, 121046276, 46025200, 24991453474)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 6) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_301_103_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_217_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_217_69_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_217_69_32.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_217_69_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 2031 2600 5573316 (323, 109, 54, 4200000) 22 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 6 2 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 268899⟩
  | 3 => ⟨239, 75, 34, 3200000, 269056⟩
  | 4 => ⟨239, 75, 34, 3200000, 269125⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 292, 4, 3006827, 3369933, 139786972583, 139044145486, 0⟩, ⟨1, 232, 3, 3369934, 3883591, 21784985260, 21538230704, 0⟩, ⟨2, 229, 3, 3883592, 4467483, 0, 0, 0⟩, ⟨3, 207, 2, 4467484, 5453344, 59452444260, 59303839617, 0⟩, ⟨4, 215, 2, 5453345, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_94_45, Koala7000.Anchor25QCert.UpperLow7040.tailRank_94_45)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_94_45, Koala7000.Anchor25QCert.UpperLow7040.tailRank_94_45)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_94_45.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (542800, 88848425, 33013510, 17166451925)
  | 1 => (228855, 28531844, 10200608, 4216357222)
  | 2 => (228855, 28531844, 10200608, 4216357222)
  | 3 => (228855, 28531844, 10200608, 4216357222)
  | 4 => (228855, 28531844, 10200608, 4216357222)
  | _ => (542800, 88848425, 33013510, 17166451925)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 6) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_282_94_45.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_216_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_216_69_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_216_69_32.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_216_69_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 2031 2600 5573316 (323, 109, 54, 4200000) 23 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 6 2 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 269103⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 298, 4, 3137898, 3637286, 109511752584, 108764741901, 0⟩, ⟨1, 235, 3, 3637287, 4116358, 0, 0, 0⟩, ⟨2, 201, 2, 4116359, 4893710, 78268450140, 78119845497, 0⟩, ⟨1, 230, 2, 4893711, 5573316, 68725994494, 68556482243, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_94_45, Koala7000.Anchor25QCert.UpperLow7040.tailRank_94_45)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_94_45, Koala7000.Anchor25QCert.UpperLow7040.tailRank_94_45)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_94_45.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (540500, 88199825, 32869875, 16983546725)
  | 1 => (227601, 28260980, 10143265, 4157850598)
  | 2 => (227601, 28260980, 10143265, 4157850598)
  | _ => (540500, 88199825, 32869875, 16983546725)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_281_94_45.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_215_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_215_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 24 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 6 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 268925⟩
  | 2 => ⟨239, 75, 34, 3200000, 269079⟩
  | 3 => ⟨239, 75, 34, 3200000, 269026⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 229, 3, 3268969, 3832463, 15522598255, 15281779643, 0⟩, ⟨1, 227, 3, 3832464, 4291620, 0, 0, 0⟩, ⟨2, 204, 2, 4291621, 5159678, 68860447200, 68711842557, 0⟩, ⟨3, 216, 2, 5159679, 5573316, 13929241320, 13785117219, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (226347, 27991370, 10085922, 4099884448)
  | 1 => (226347, 27991370, 10085922, 4099884448)
  | 2 => (226347, 27991370, 10085922, 4099884448)
  | 3 => (226347, 27991370, 10085922, 4099884448)
  | _ => (226347, 27991370, 10085922, 4099884448)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 6) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_214_69_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_214_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_214_69_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_214_69_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2031 2600 5573316 (323, 109, 54, 4200000) 25 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 6 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p25

namespace p26
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 179371⟩
  | 2 => ⟨239, 75, 34, 3200000, 119644⟩
  | 3 => ⟨239, 75, 34, 3200000, 53375⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 231, 3, 3400040, 4005273, 18773789579, 18529123243, 0⟩, ⟨1, 231, 3, 4005274, 4365212, 0, 0, 0⟩, ⟨2, 241, 3, 4365213, 5134347, 0, 0, 0⟩, ⟨3, 248, 3, 5134348, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (225093, 27723014, 10028579, 4042456264)
  | 1 => (225093, 27723014, 10028579, 4042456264)
  | 2 => (225093, 27723014, 10028579, 4042456264)
  | 3 => (225093, 27723014, 10028579, 4042456264)
  | _ => (225093, 27723014, 10028579, 4042456264)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 26) (b.w - 6) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_213_69_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_213_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_213_69_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_213_69_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2031 2600 5573316 (323, 109, 54, 4200000) 26 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 26 6 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p26

namespace p27
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 79877⟩
  | 2 => ⟨239, 75, 34, 3200000, 35688⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 235, 3, 3531111, 4156173, 4472985260, 4228378474, 0⟩, ⟨1, 236, 3, 4156174, 4727914, 0, 0, 0⟩, ⟨2, 241, 3, 4727915, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (223839, 27455912, 9971236, 3985563538)
  | 1 => (223839, 27455912, 9971236, 3985563538)
  | 2 => (223839, 27455912, 9971236, 3985563538)
  | _ => (223839, 27455912, 9971236, 3985563538)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 27) (b.w - 6) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_212_69_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_212_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_212_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 27 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 27 6 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p27

namespace p28
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 315, 4, 3662182, 4196572, 80352196638, 79469866520, 0⟩, ⟨1, 216, 2, 4196573, 4760401, 100454011949, 100287493078, 0⟩, ⟨1, 227, 2, 4760402, 5573316, 77813997386, 77644505779, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_103_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_103_52)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_103_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_103_52)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_103_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (673842, 116110280, 44892484, 23518010438)
  | 1 => (222585, 27190064, 9913893, 3929203762)
  | _ => (673842, 116110280, 44892484, 23518010438)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 28) (b.w - 6) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_295_103_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_211_69_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 28 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 28 6 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p28

namespace p29
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 314, 4, 3793253, 4150852, 0, 0, 0⟩, ⟨0, 292, 3, 4150853, 4618011, 301275943189, 300258863744, 0⟩, ⟨1, 224, 2, 4618012, 5436410, 87004400286, 86834919795, 0⟩, ⟨1, 240, 2, 5436411, 5573316, 43660383015, 43489423302, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_103_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_103_52)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_103_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_103_52)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_103_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (671086, 115297260, 44703698, 23278169538)
  | 1 => (221331, 26925470, 9856550, 3873374428)
  | _ => (671086, 115297260, 44703698, 23278169538)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 29) (b.w - 6) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_294_103_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_210_69_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 29 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 29 6 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p29

namespace p30
private def book : Nat → BankSpec
  | 0 => ⟨180, 58, 25, 3200000, 838⟩
  | 1 => ⟨239, 75, 34, 3200000, 10797⟩
  | 2 => ⟨239, 75, 34, 3200000, 269037⟩
  | _ => ⟨180, 58, 25, 3200000, 838⟩
private def bonds : List AQInterval := [⟨0, 176, 2, 3924324, 4191122, 2105415458, 2031891058, 0⟩, ⟨1, 205, 2, 4191123, 4840948, 71490844260, 71340746103, 0⟩, ⟨2, 212, 2, 4840949, 5573316, 20706847200, 20564216613, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_58_25, tailRank_58_25)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_58_25, tailRank_58_25)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_58_25.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (134368, 13974051, 4996862, 1722182059)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (134368, 13974051, 4996862, 1722182059)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_180_58_25.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_52_23, tailRank_52_23)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | _ => (baseRank_52_23, tailRank_52_23)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => rank_eq_52_23.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (90000, 7875780, 2999060, 811884780)
  | 1 => (220077, 26662130, 9799207, 3818073028)
  | 2 => (220077, 26662130, 9799207, 3818073028)
  | _ => (90000, 7875780, 2999060, 811884780)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 30) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_150_52_23.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_209_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_209_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 30 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 30 6 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p30

namespace p31
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 179494⟩
  | 2 => ⟨239, 75, 34, 3200000, 269014⟩
  | _ => ⟨323, 109, 54, 4200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 319, 4, 4055395, 4403382, 0, 0, 0⟩, ⟨1, 205, 2, 4403383, 5200582, 54191650140, 54046032525, 0⟩, ⟨2, 217, 2, 5200583, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_103_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_103_52)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_103_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_103_52)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_103_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (665574, 113679488, 44326126, 22803352078)
  | 1 => (218823, 26400044, 9741864, 3763297054)
  | 2 => (218823, 26400044, 9741864, 3763297054)
  | _ => (665574, 113679488, 44326126, 22803352078)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 31) (b.w - 6) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_292_103_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_208_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_208_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 31 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 31 6 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | 1 => ⟨239, 75, 34, 3200000, 269044⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 201, 2, 4186466, 4780160, 48332488239, 48202722834, 0⟩, ⟨1, 211, 2, 4780161, 5573316, 35375644260, 35230026645, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_29.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (162615, 17010380, 6774690, 2085494270)
  | 1 => (217569, 26139212, 9684521, 3709043998)
  | _ => (162615, 17010380, 6774690, 2085494270)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 32) (b.w - 6) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_178_65_29.symm
  | 1, _ => groupStats_207_69_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 32 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 32 6 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p32

namespace p33
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 298, 3, 4317537, 4534784, 280398824866, 279746992154, 0⟩, ⟨1, 219, 2, 4534785, 5053574, 73593214877, 73431190840, 0⟩, ⟨1, 231, 2, 5053575, 5573316, 53388397386, 53221936080, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_103_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_103_52)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_103_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_103_52)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_103_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (660062, 112072740, 43948554, 22334983658)
  | 1 => (216315, 25879634, 9627178, 3655311352)
  | _ => (660062, 112072740, 43948554, 22334983658)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 33) (b.w - 6) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_290_103_52.symm
  | 1, _ => groupStats_206_69_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 33 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 33 6 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p33

namespace p34
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 53225⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 53225⟩
private def bonds : List AQInterval := [⟨0, 294, 3, 4448608, 4878133, 251007261624, 250372800044, 0⟩, ⟨1, 227, 2, 4878134, 5506168, 59932403193, 59767435401, 0⟩, ⟨1, 238, 2, 5506169, 5573316, 37356388735, 37188481952, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_103_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_103_52)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_103_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_103_52)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_103_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (657306, 111273500, 43759768, 22103204058)
  | 1 => (215061, 25621310, 9569835, 3602096608)
  | _ => (657306, 111273500, 43759768, 22103204058)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 34) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_289_103_52.symm
  | 1, _ => groupStats_205_69_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 34 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 34 6 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p34

namespace p35
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 3522⟩
  | 1 => ⟨239, 75, 34, 3200000, 269065⟩
  | _ => ⟨323, 109, 54, 4200000, 3522⟩
private def bonds : List AQInterval := [⟨0, 289, 3, 4579679, 5489266, 145797335460, 145202131622, 0⟩, ⟨1, 218, 2, 5489267, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_103_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_103_52)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_103_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_103_52)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_103_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (654550, 110477016, 43570982, 21873020182)
  | 1 => (213807, 25364240, 9512492, 3549397258)
  | _ => (654550, 110477016, 43570982, 21873020182)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 35) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_288_103_52.symm
  | 1, _ => groupStats_204_69_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 35 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 35 6 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p35

namespace p36
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 23911⟩
  | _ => ⟨323, 109, 54, 4200000, 23911⟩
private def bonds : List AQInterval := [⟨0, 290, 3, 4710750, 5573316, 84548753940, 83966676113, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_103_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_103_52)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_103_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_103_52)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_103_52.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (651794, 109683288, 43382196, 21644426518)
  | _ => (651794, 109683288, 43382196, 21644426518)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 36) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_287_103_52.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 36 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 36 6 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p36

namespace p37
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 3416⟩
  | _ => ⟨239, 75, 34, 3200000, 3416⟩
private def bonds : List AQInterval := [⟨0, 223, 2, 4841821, 5573316, 49311614877, 49152603276, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (211299, 24853862, 9397806, 3445534708)
  | _ => (211299, 24853862, 9397806, 3445534708)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 37) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_202_69_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 37 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 37 6 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p37

namespace p38
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 7300⟩
  | _ => ⟨239, 75, 34, 3200000, 7300⟩
private def bonds : List AQInterval := [⟨0, 217, 2, 4972892, 5573316, 33826832500, 33676738313, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (210045, 24600554, 9340463, 3394366492)
  | _ => (210045, 24600554, 9340463, 3394366492)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 38) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_201_69_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 38 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 38 6 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p38

namespace p39
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 35688⟩
  | _ => ⟨239, 75, 34, 3200000, 35688⟩
private def bonds : List AQInterval := [⟨0, 219, 2, 5103963, 5573316, 21788432500, 21639831827, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (208791, 24348500, 9283120, 3343703638)
  | _ => (208791, 24348500, 9283120, 3343703638)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 39) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_200_69_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 39 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 39 6 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p39

namespace p40
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 316, 3, 5235034, 5573316, 68445797420, 67803103251, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_103_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_103_52)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_103_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_103_52)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_103_52.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (640770, 106535936, 42627052, 20745843742)
  | _ => (640770, 106535936, 42627052, 20745843742)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 40) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_283_103_52.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 40 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 40 6 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p40

namespace p41
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 237, 2, 5366105, 5573316, 48252385870, 48081989897, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (206283, 23848154, 9168434, 3243883984)
  | _ => (206283, 23848154, 9168434, 3243883984)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 41) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_198_69_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 41 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 41 6 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p41

theorem choose (d : Nat) (hd : 6 - 2 ≤ d) (hdHi : d ≤ 41)
    (hLive : lamStartExact d 6 2031 2600 ≤ 5573316) (hReg : Regular d 6 2) : HasBook d 6 2 := by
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

end R6H2

end Koala7000.Anchor25QCert.RegularTail7040

end BundlePiece1

section BundlePiece2

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularTail7040

namespace R6H3

namespace p3
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 252, 7, 385407, 920714, 29314402314, 27723683658, 0⟩, ⟨1, 198, 5, 920715, 1229945, 0, 0, 0⟩, ⟨1, 199, 5, 1229946, 1559501, 0, 0, 0⟩, ⟨1, 185, 1, 1559502, 5573316, 414553395085, 414420613274, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_87_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_87_40)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_87_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_87_40)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_87_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (500856, 84944128, 28229484, 17192593304)
  | 1 => (252720, 34048144, 11266688, 5477474912)
  | _ => (500856, 84944128, 28229484, 17192593304)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 3) (b.w - 6) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_297_87_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_236_69_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 3 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 3 6 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p3

namespace p4
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 268886⟩
  | _ => ⟨239, 75, 34, 3200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 193, 5, 516478, 971854, 65460911625, 64861905321, 0⟩, ⟨1, 199, 5, 971855, 1272320, 149411635, 0, 0⟩, ⟨2, 200, 5, 1272321, 1587638, 0, 0, 0⟩, ⟨0, 200, 4, 1587639, 2060354, 0, 0, 0⟩, ⟨0, 200, 2, 2060355, 5573316, 0, 0, 0⟩]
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
  | 0 => (251472, 33753616, 11209744, 5407966304)
  | 1 => (251472, 33753616, 11209744, 5407966304)
  | 2 => (251472, 33753616, 11209744, 5407966304)
  | _ => (251472, 33753616, 11209744, 5407966304)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 4) (b.w - 6) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_235_69_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_235_69_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_235_69_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 4 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 4 6 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p4

namespace p5
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 268858⟩
  | _ => ⟨239, 75, 34, 3200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 198, 5, 647549, 1143875, 41499311625, 40903278057, 0⟩, ⟨1, 205, 5, 1143876, 1442914, 0, 0, 0⟩, ⟨2, 206, 5, 1442915, 1797885, 0, 0, 0⟩, ⟨0, 192, 3, 1797886, 2460861, 83296262373, 82931397394, 0⟩, ⟨0, 202, 2, 2460862, 5573316, 0, 0, 0⟩]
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
  | 0 => (250224, 33460336, 11152800, 5339045504)
  | 1 => (250224, 33460336, 11152800, 5339045504)
  | 2 => (250224, 33460336, 11152800, 5339045504)
  | _ => (250224, 33460336, 11152800, 5339045504)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 5) (b.w - 6) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_234_69_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_234_69_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_234_69_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 5 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 5 6 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p5

namespace p6
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 179343⟩
  | _ => ⟨239, 75, 34, 3200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 202, 5, 778620, 1278632, 17537711625, 16944650793, 0⟩, ⟨1, 210, 5, 1278633, 1551470, 0, 0, 0⟩, ⟨2, 209, 5, 1551471, 1913014, 0, 0, 0⟩, ⟨0, 207, 4, 1913015, 2386289, 0, 0, 0⟩, ⟨0, 203, 2, 2386290, 5573316, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 6 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 6 6 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p6

namespace p7
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 205, 5, 909691, 1374377, 0, 0, 0⟩, ⟨1, 203, 4, 1374378, 1658984, 67576800579, 67251046596, 0⟩, ⟨1, 212, 4, 1658985, 2006835, 29087194780, 28763913710, 0⟩, ⟨1, 209, 4, 2006836, 2435745, 0, 0, 0⟩, ⟨1, 205, 2, 2435746, 5573316, 0, 0, 0⟩]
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
  | 0 => (247728, 32877520, 11038912, 5202957344)
  | 1 => (247728, 32877520, 11038912, 5202957344)
  | _ => (247728, 32877520, 11038912, 5202957344)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 7) (b.w - 6) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_232_69_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_232_69_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 7 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 7 6 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p7

namespace p8
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 268, 6, 1040762, 1516416, 33673373412, 32308839948, 0⟩, ⟨1, 208, 4, 1516417, 1828570, 48962394780, 48636647943, 0⟩, ⟨2, 217, 4, 1828571, 2187894, 10543188996, 10219912293, 0⟩, ⟨1, 214, 4, 2187895, 2647481, 0, 0, 0⟩, ⟨1, 206, 2, 2647482, 5573316, 0, 0, 0⟩]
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
  | 0, _ => groupStats_292_87_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_231_69_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_231_69_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 8 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 8 6 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p8

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 261, 6, 1171833, 1564063, 0, 0, 0⟩, ⟨1, 209, 4, 1564064, 1878814, 50223188996, 49894989493, 0⟩, ⟨2, 218, 4, 1878815, 2236911, 11915983229, 11590246714, 0⟩, ⟨1, 214, 4, 2236912, 2663479, 0, 0, 0⟩, ⟨1, 208, 2, 2663480, 5573316, 196838610092, 196577835778, 0⟩]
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
  | 0 => (489048, 81466672, 27548556, 16168448072)
  | 1 => (245232, 32299696, 10925024, 5069190464)
  | 2 => (245232, 32299696, 10925024, 5069190464)
  | _ => (489048, 81466672, 27548556, 16168448072)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_291_87_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_230_69_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_230_69_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 9 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 9 6 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 276, 6, 1302904, 1650428, 60389618688, 58801545243, 0⟩, ⟨1, 212, 4, 1650429, 1965840, 28911194780, 28587935545, 0⟩, ⟨2, 221, 4, 1965841, 2298805, 16111166041, 15778085423, 0⟩, ⟨1, 216, 4, 2298806, 2729715, 0, 0, 0⟩, ⟨2, 208, 2, 2729716, 4437312, 211490788735, 211301278403, 0⟩, ⟨2, 249, 3, 4437313, 5573316, 0, 0, 0⟩]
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
  | 0 => (571455, 97276635, 34766235, 19621311345)
  | 1 => (243984, 32012656, 10868080, 5003171264)
  | 2 => (243984, 32012656, 10868080, 5003171264)
  | _ => (571455, 97276635, 34766235, 19621311345)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 6) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_295_94_44.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_229_69_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_229_69_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 10 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 6 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1286⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 268871⟩
  | 3 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨284, 88, 43, 2000000, 1286⟩
private def bonds : List AQInterval := [⟨0, 255, 5, 1433975, 1825964, 39626291355, 38940093132, 0⟩, ⟨1, 217, 4, 1825965, 2150277, 10287188996, 9963944053, 0⟩, ⟨1, 221, 4, 2150278, 2501034, 0, 0, 0⟩, ⟨2, 221, 4, 2501035, 2979856, 0, 0, 0⟩, ⟨3, 211, 2, 2979857, 5573316, 202303585870, 202114077920, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_284_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_82_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_82_40)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_82_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_82_40)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_82_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (410779, 64233142, 21864357, 11962663726)
  | 1 => (242736, 31726864, 10811136, 4937724896)
  | 2 => (242736, 31726864, 10811136, 4937724896)
  | 3 => (242736, 31726864, 10811136, 4937724896)
  | _ => (410779, 64233142, 21864357, 11962663726)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 6) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_273_82_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_228_69_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_228_69_31.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_228_69_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2031 2600 5573316 (323, 109, 54, 4200000) 11 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 6 3 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 268896⟩
  | 3 => ⟨239, 75, 34, 3200000, 268861⟩
  | 4 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 260, 5, 1565046, 1998797, 30349561080, 29375284968, 0⟩, ⟨1, 214, 4, 1998798, 2325459, 0, 0, 0⟩, ⟨2, 216, 4, 2325460, 2704797, 0, 0, 0⟩, ⟨3, 226, 4, 2704798, 3191567, 0, 0, 0⟩, ⟨4, 212, 2, 3191568, 5573316, 187529188735, 187342651139, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_284_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_82_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_82_40)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_82_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_82_40)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_82_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (409016, 63751843, 21768294, 11831269099)
  | 1 => (241488, 31442320, 10754192, 4872848864)
  | 2 => (241488, 31442320, 10754192, 4872848864)
  | 3 => (241488, 31442320, 10754192, 4872848864)
  | 4 => (241488, 31442320, 10754192, 4872848864)
  | _ => (409016, 63751843, 21768294, 11831269099)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_272_82_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_227_69_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_227_69_31.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_227_69_31.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_227_69_31.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 2031 2600 5573316 (323, 109, 54, 4200000) 12 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 6 3 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 268885⟩
  | 3 => ⟨239, 75, 34, 3200000, 23883⟩
  | _ => ⟨239, 75, 34, 3200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 214, 4, 1696117, 2119159, 30879183229, 30551094092, 0⟩, ⟨1, 220, 4, 2119160, 2439027, 0, 0, 0⟩, ⟨2, 219, 4, 2439028, 2842645, 0, 0, 0⟩, ⟨3, 232, 4, 2842646, 3347569, 0, 0, 0⟩, ⟨1, 209, 2, 3347570, 5573316, 121815504423, 121564037663, 0⟩]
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
  | 0 => (240240, 31159024, 10697248, 4808540672)
  | 1 => (240240, 31159024, 10697248, 4808540672)
  | 2 => (240240, 31159024, 10697248, 4808540672)
  | 3 => (240240, 31159024, 10697248, 4808540672)
  | _ => (240240, 31159024, 10697248, 4808540672)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 6) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_226_69_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_226_69_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_226_69_31.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_226_69_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2031 2600 5573316 (323, 109, 54, 4200000) 13 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 6 3 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 119677⟩
  | 2 => ⟨239, 75, 34, 3200000, 79912⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 218, 4, 1827188, 2239598, 10911183229, 10585571372, 0⟩, ⟨0, 224, 4, 2239599, 2567745, 0, 0, 0⟩, ⟨1, 222, 4, 2567746, 2992033, 0, 0, 0⟩, ⟨2, 228, 4, 2992034, 3537516, 0, 0, 0⟩, ⟨0, 210, 2, 3537517, 5573316, 112468905130, 112218597932, 0⟩]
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
  | 0 => (238992, 30876976, 10640304, 4744797824)
  | 1 => (238992, 30876976, 10640304, 4744797824)
  | 2 => (238992, 30876976, 10640304, 4744797824)
  | _ => (238992, 30876976, 10640304, 4744797824)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 6) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_225_69_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_225_69_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_225_69_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 14 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 6 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨323, 109, 54, 4200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | 3 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 283, 5, 1958259, 2379624, 25437144510, 24300358830, 0⟩, ⟨1, 294, 5, 2379625, 2717401, 70781452379, 69127092354, 0⟩, ⟨2, 214, 3, 2717402, 3147810, 43426624515, 43192769283, 0⟩, ⟨3, 226, 3, 3147811, 3723913, 23279398255, 23037617315, 0⟩, ⟨3, 211, 2, 3723914, 5573316, 103250654869, 103001491311, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_300_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_87_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_87_40)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_103_51, Koala7000.Anchor25QCert.UpperLow7040.tailRank_103_51)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_87_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_87_40)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_87_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_103_51.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (477240, 78060064, 26867628, 15185607224)
  | 1 => (709670, 126930336, 47346702, 26786168942)
  | 2 => (237744, 30596176, 10583360, 4681617824)
  | 3 => (237744, 30596176, 10583360, 4681617824)
  | _ => (477240, 78060064, 26867628, 15185607224)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 6) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_285_87_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_308_103_51.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_224_69_31.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_224_69_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2031 2600 5573316 (323, 109, 54, 4200000) 15 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 6 3 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 288, 5, 2089330, 2479101, 90716682240, 89388276570, 0⟩, ⟨1, 207, 3, 2479102, 2805373, 73481028915, 73245191859, 0⟩, ⟨1, 216, 3, 2805374, 3223348, 47263415731, 47025597248, 0⟩, ⟨2, 228, 3, 3223349, 3804891, 5276202610, 5038384127, 0⟩, ⟨2, 218, 2, 3804892, 5573316, 134085994494, 133908373518, 0⟩]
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
  | 0 => (557685, 93248910, 33907185, 18443161620)
  | 1 => (236496, 30316624, 10526416, 4618998176)
  | 2 => (236496, 30316624, 10526416, 4618998176)
  | _ => (557685, 93248910, 33907185, 18443161620)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 6) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_289_94_44.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_223_69_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_223_69_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 16 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 16 6 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 269594⟩
  | 4 => ⟨239, 75, 34, 3200000, 269770⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 294, 5, 2220401, 2658460, 46652682240, 45329743260, 0⟩, ⟨1, 212, 3, 2658461, 3030609, 61298620120, 61060802828, 0⟩, ⟨2, 222, 3, 3030610, 3524252, 37161002610, 36919228419, 0⟩, ⟨3, 173, 2, 3524253, 4119926, 51878114820, 51758462196, 0⟩, ⟨4, 149, 1, 4119927, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_94_44, Koala7000.Anchor25QCert.UpperLow7040.tailRank_94_44)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_94_44, Koala7000.Anchor25QCert.UpperLow7040.tailRank_94_44)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_94_44.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (555390, 92585655, 33764010, 18251480925)
  | 1 => (235248, 30038320, 10469472, 4556936384)
  | 2 => (235248, 30038320, 10469472, 4556936384)
  | 3 => (235248, 30038320, 10469472, 4556936384)
  | 4 => (235248, 30038320, 10469472, 4556936384)
  | _ => (555390, 92585655, 33764010, 18251480925)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 6) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_288_94_44.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_222_69_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_222_69_31.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_222_69_31.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_222_69_31.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 2031 2600 5573316 (323, 109, 54, 4200000) 17 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 6 3 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 303, 5, 2351472, 2761497, 136921408299, 135800160405, 0⟩, ⟨1, 215, 3, 2761498, 3122375, 45324220120, 45088384652, 0⟩, ⟨2, 225, 3, 3122376, 3636583, 21186602610, 20946810243, 0⟩, ⟨1, 225, 3, 3636584, 4236946, 0, 0, 0⟩, ⟨1, 221, 2, 4236947, 5573316, 107397997386, 107224835514, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_103_51, Koala7000.Anchor25QCert.UpperLow7040.tailRank_103_51)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_103_51, Koala7000.Anchor25QCert.UpperLow7040.tailRank_103_51)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_103_51.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (701402, 124392060, 46780344, 26006912698)
  | 1 => (234000, 29761264, 10412528, 4495429952)
  | 2 => (234000, 29761264, 10412528, 4495429952)
  | _ => (701402, 124392060, 46780344, 26006912698)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 6) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_103_51.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_221_69_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_221_69_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 18 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 18 6 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 269588⟩
  | 4 => ⟨239, 75, 34, 3200000, 269066⟩
  | 5 => ⟨239, 75, 34, 3200000, 269053⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 306, 5, 2482543, 2707291, 148223563604, 147083503468, 0⟩, ⟨1, 213, 3, 2707292, 3043751, 41529028915, 41297155904, 0⟩, ⟨2, 223, 3, 3043752, 3500595, 38962598255, 38718871618, 0⟩, ⟨3, 173, 2, 3500596, 4059904, 51878114820, 51758462196, 0⟩, ⟨4, 202, 2, 4059905, 4994738, 75110047200, 74960667216, 0⟩, ⟨5, 213, 2, 4994739, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 5 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 6 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 5, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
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
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 5, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 6, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_103_51, Koala7000.Anchor25QCert.UpperLow7040.tailRank_103_51)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | 5 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_103_51, Koala7000.Anchor25QCert.UpperLow7040.tailRank_103_51)
private theorem hpT : ∀ i, decide (i < 6) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_103_51.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | 5, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (698646, 123551480, 46591558, 25750535798)
  | 1 => (232752, 29485456, 10355584, 4434476384)
  | 2 => (232752, 29485456, 10355584, 4434476384)
  | 3 => (232752, 29485456, 10355584, 4434476384)
  | 4 => (232752, 29485456, 10355584, 4434476384)
  | 5 => (232752, 29485456, 10355584, 4434476384)
  | _ => (698646, 123551480, 46591558, 25750535798)
private theorem hpS : ∀ i, decide (i < 6) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 6) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_304_103_51.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_220_69_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_220_69_31.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_220_69_31.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_220_69_31.symm
  | 5, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_220_69_31.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 6 book 2031 2600 5573316 (323, 109, 54, 4200000) 19 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 6)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 19 6 3 :=
  ⟨6, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 269117⟩
  | 3 => ⟨239, 75, 34, 3200000, 269265⟩
  | _ => ⟨323, 109, 54, 4200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 313, 5, 2613614, 2929368, 87508334021, 86362268466, 0⟩, ⟨1, 219, 3, 2929369, 3289681, 31225015731, 30989187012, 0⟩, ⟨1, 229, 3, 3289682, 3812023, 7119398255, 6879622165, 0⟩, ⟨2, 197, 2, 3812024, 4481672, 79372456020, 79226048772, 0⟩, ⟨3, 173, 1, 4481673, 5573316, 183081437565, 182994237309, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_103_51, Koala7000.Anchor25QCert.UpperLow7040.tailRank_103_51)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_103_51, Koala7000.Anchor25QCert.UpperLow7040.tailRank_103_51)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_103_51.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (695890, 122713656, 46402772, 25495837302)
  | 1 => (231504, 29210896, 10298640, 4374073184)
  | 2 => (231504, 29210896, 10298640, 4374073184)
  | 3 => (231504, 29210896, 10298640, 4374073184)
  | _ => (695890, 122713656, 46402772, 25495837302)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 6) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_303_103_51.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_219_69_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_219_69_31.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_219_69_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2031 2600 5573316 (323, 109, 54, 4200000) 20 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 6 3 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 269589⟩
  | 3 => ⟨239, 75, 34, 3200000, 269077⟩
  | 4 => ⟨239, 75, 34, 3200000, 881⟩
  | _ => ⟨323, 109, 54, 4200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 318, 5, 2744685, 3127694, 18057134021, 16917633258, 0⟩, ⟨1, 225, 3, 3127695, 3592192, 20949802610, 20710039621, 0⟩, ⟨2, 174, 2, 3592193, 4105110, 37324517760, 37207837872, 0⟩, ⟨3, 202, 2, 4105111, 4990869, 75110047200, 74960667216, 0⟩, ⟨4, 216, 2, 4990870, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_103_51, Koala7000.Anchor25QCert.UpperLow7040.tailRank_103_51)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_103_51, Koala7000.Anchor25QCert.UpperLow7040.tailRank_103_51)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_103_51.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (693134, 121878588, 46213986, 25242811698)
  | 1 => (230256, 28937584, 10241696, 4314217856)
  | 2 => (230256, 28937584, 10241696, 4314217856)
  | 3 => (230256, 28937584, 10241696, 4314217856)
  | 4 => (230256, 28937584, 10241696, 4314217856)
  | _ => (693134, 121878588, 46213986, 25242811698)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 6) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_302_103_51.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_218_69_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_218_69_31.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_218_69_31.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_218_69_31.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 2031 2600 5573316 (323, 109, 54, 4200000) 21 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 6 3 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 268917⟩
  | 3 => ⟨239, 75, 34, 3200000, 269057⟩
  | 4 => ⟨239, 75, 34, 3200000, 269047⟩
  | _ => ⟨323, 109, 54, 4200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 321, 5, 2875756, 3258047, 0, 0, 0⟩, ⟨1, 228, 3, 3258048, 3752668, 4975402610, 4737621445, 0⟩, ⟨2, 226, 3, 3752669, 4292413, 0, 0, 0⟩, ⟨3, 205, 2, 4292414, 5240492, 65702044260, 65552664276, 0⟩, ⟨4, 216, 2, 5240493, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_103_51, Koala7000.Anchor25QCert.UpperLow7040.tailRank_103_51)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_103_51, Koala7000.Anchor25QCert.UpperLow7040.tailRank_103_51)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_103_51.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (690378, 121046276, 46025200, 24991453474)
  | 1 => (229008, 28665520, 10184752, 4254907904)
  | 2 => (229008, 28665520, 10184752, 4254907904)
  | 3 => (229008, 28665520, 10184752, 4254907904)
  | 4 => (229008, 28665520, 10184752, 4254907904)
  | _ => (690378, 121046276, 46025200, 24991453474)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 6) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_301_103_51.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_217_69_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_217_69_31.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_217_69_31.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_217_69_31.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 2031 2600 5573316 (323, 109, 54, 4200000) 22 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 6 3 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 269108⟩
  | 3 => ⟨239, 75, 34, 3200000, 269019⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 294, 4, 3006827, 3445866, 133111752584, 132361814026, 0⟩, ⟨1, 234, 3, 3445867, 3954696, 0, 0, 0⟩, ⟨2, 199, 2, 3954697, 4682963, 67391656020, 67246735140, 0⟩, ⟨3, 211, 2, 4682964, 5573316, 29759644260, 29614723380, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_94_44, Koala7000.Anchor25QCert.UpperLow7040.tailRank_94_44)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_94_44, Koala7000.Anchor25QCert.UpperLow7040.tailRank_94_44)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_94_44.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (541620, 88654320, 32904960, 17129044620)
  | 1 => (227760, 28394704, 10127808, 4196140832)
  | 2 => (227760, 28394704, 10127808, 4196140832)
  | 3 => (227760, 28394704, 10127808, 4196140832)
  | _ => (541620, 88654320, 32904960, 17129044620)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_282_94_44.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_216_69_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_216_69_31.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_216_69_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2031 2600 5573316 (323, 109, 54, 4200000) 23 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 6 3 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 269080⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 228, 3, 3137898, 3678618, 25720989579, 25475461356, 0⟩, ⟨0, 236, 3, 3678619, 4116736, 0, 0, 0⟩, ⟨1, 202, 2, 4116737, 4938771, 75110047200, 74960667216, 0⟩, ⟨0, 229, 2, 4938772, 5573316, 59471597386, 59304381383, 0⟩]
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
  | 0 => (226512, 28125136, 10070864, 4137914144)
  | 1 => (226512, 28125136, 10070864, 4137914144)
  | _ => (226512, 28125136, 10070864, 4137914144)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 6) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_215_69_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_215_69_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 24 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 6 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 269150⟩
  | 2 => ⟨239, 75, 34, 3200000, 269070⟩
  | 3 => ⟨239, 75, 34, 3200000, 269031⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 229, 3, 3268969, 3852155, 6229798255, 5990132531, 0⟩, ⟨1, 196, 2, 3852156, 4345587, 76799658960, 76654738080, 0⟩, ⟨2, 205, 2, 4345588, 5266751, 48575650140, 48430729260, 0⟩, ⟨3, 217, 2, 5266752, 5573316, 0, 0, 0⟩]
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
  | 0 => (225264, 27856816, 10013920, 4080225344)
  | 1 => (225264, 27856816, 10013920, 4080225344)
  | 2 => (225264, 27856816, 10013920, 4080225344)
  | 3 => (225264, 27856816, 10013920, 4080225344)
  | _ => (225264, 27856816, 10013920, 4080225344)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 6) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_214_69_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_214_69_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_214_69_31.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_214_69_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2031 2600 5573316 (323, 109, 54, 4200000) 25 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 6 3 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p25

namespace p26
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 79887⟩
  | 2 => ⟨239, 75, 34, 3200000, 119712⟩
  | 3 => ⟨239, 75, 34, 3200000, 35711⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 234, 3, 3400040, 4007902, 9723906975, 9368169567, 0⟩, ⟨1, 232, 3, 4007903, 4462271, 0, 0, 0⟩, ⟨2, 236, 3, 4462272, 5295409, 0, 0, 0⟩, ⟨3, 243, 3, 5295410, 5573316, 0, 0, 0⟩]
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
  | 0 => (224016, 27589744, 9956976, 4023071936)
  | 1 => (224016, 27589744, 9956976, 4023071936)
  | 2 => (224016, 27589744, 9956976, 4023071936)
  | 3 => (224016, 27589744, 9956976, 4023071936)
  | _ => (224016, 27589744, 9956976, 4023071936)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 26) (b.w - 6) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_213_69_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_213_69_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_213_69_31.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_213_69_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2031 2600 5573316 (323, 109, 54, 4200000) 26 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 26 6 3 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p26

namespace p27
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 312, 4, 3531111, 4117467, 143818384612, 142925281105, 0⟩, ⟨1, 215, 2, 4117468, 4683150, 108588409025, 108419720152, 0⟩, ⟨1, 228, 2, 4683151, 5573316, 74002794494, 73832627590, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_103_51, Koala7000.Anchor25QCert.UpperLow7040.tailRank_103_51)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_103_51, Koala7000.Anchor25QCert.UpperLow7040.tailRank_103_51)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_103_51.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (676598, 116926056, 45081270, 23759480134)
  | 1 => (222768, 27323920, 9900032, 3966451424)
  | _ => (676598, 116926056, 45081270, 23759480134)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 27) (b.w - 6) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_296_103_51.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_212_69_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 27 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 27 6 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p27

namespace p28
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 314, 4, 3662182, 4115118, 74720008691, 73842995991, 0⟩, ⟨1, 212, 2, 4115119, 4636298, 100834817809, 100670578115, 0⟩, ⟨1, 227, 2, 4636299, 5491565, 88386791610, 88213695243, 0⟩, ⟨1, 240, 2, 5491566, 5573316, 37180383015, 37010227227, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_103_51, Koala7000.Anchor25QCert.UpperLow7040.tailRank_103_51)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_103_51, Koala7000.Anchor25QCert.UpperLow7040.tailRank_103_51)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_103_51.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (673842, 116110280, 44892484, 23518010438)
  | 1 => (221520, 27059344, 9843088, 3910361312)
  | _ => (673842, 116110280, 44892484, 23518010438)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 28) (b.w - 6) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_295_103_51.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_211_69_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 28 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 28 6 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p28

namespace p29
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨323, 109, 54, 4200000, 53295⟩
  | 2 => ⟨239, 75, 34, 3200000, 269056⟩
  | 3 => ⟨239, 75, 34, 3200000, 269079⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 312, 4, 3793253, 4051199, 0, 0, 0⟩, ⟨1, 272, 3, 4051200, 4647715, 224799409380, 224226084212, 0⟩, ⟨2, 209, 2, 4647716, 5542139, 41740444260, 41594037012, 0⟩, ⟨3, 218, 2, 5542140, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_103_51, Koala7000.Anchor25QCert.UpperLow7040.tailRank_103_51)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_103_51, Koala7000.Anchor25QCert.UpperLow7040.tailRank_103_51)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_103_51, Koala7000.Anchor25QCert.UpperLow7040.tailRank_103_51)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_103_51.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_103_51.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (671086, 115297260, 44703698, 23278169538)
  | 1 => (671086, 115297260, 44703698, 23278169538)
  | 2 => (220272, 26796016, 9786144, 3854799104)
  | 3 => (220272, 26796016, 9786144, 3854799104)
  | _ => (671086, 115297260, 44703698, 23278169538)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 29) (b.w - 6) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_294_103_51.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_294_103_51.symm
  | 2, _ => groupStats_210_69_31.symm
  | 3, _ => groupStats_210_69_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2031 2600 5573316 (323, 109, 54, 4200000) 29 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 29 6 3 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p29

namespace p30
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨210, 71, 31, 3200000, 35712⟩
  | 2 => ⟨239, 75, 34, 3200000, 269076⟩
  | 3 => ⟨239, 75, 34, 3200000, 269020⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 313, 4, 3924324, 3996637, 0, 0, 0⟩, ⟨1, 188, 2, 3996638, 4456501, 29279716625, 29163584200, 0⟩, ⟨2, 206, 2, 4456502, 5314708, 51148447200, 51002039952, 0⟩, ⟨3, 218, 2, 5314709, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_31)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (230256, 28116160, 10490000, 4050029200)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_210_71_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_103_51, Koala7000.Anchor25QCert.UpperLow7040.tailRank_103_51)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_28, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_28)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_103_51, Koala7000.Anchor25QCert.UpperLow7040.tailRank_103_51)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_103_51.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_28.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (668330, 114486996, 44514912, 23039951922)
  | 1 => (163647, 17282666, 6797020, 2141430644)
  | 2 => (219024, 26533936, 9729200, 3799762304)
  | 3 => (219024, 26533936, 9729200, 3799762304)
  | _ => (668330, 114486996, 44514912, 23039951922)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 30) (b.w - 6) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_293_103_51.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_180_65_28.symm
  | 2, _ => groupStats_209_69_31.symm
  | 3, _ => groupStats_209_69_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2031 2600 5573316 (323, 109, 54, 4200000) 30 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 30 6 3 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p30

namespace p31
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | 1 => ⟨239, 75, 34, 3200000, 269043⟩
  | 2 => ⟨239, 75, 34, 3200000, 269038⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 199, 2, 4055395, 4596238, 51346888239, 51216748860, 0⟩, ⟨1, 209, 2, 4596239, 5472916, 41740444260, 41594037012, 0⟩, ⟨2, 219, 2, 5472917, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_31)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_31)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (230256, 28116160, 10490000, 4050029200)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (230256, 28116160, 10490000, 4050029200)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_210_71_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_28, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_28)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_28, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_28)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_28.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (162545, 17084306, 6749837, 2105725844)
  | 1 => (217776, 26273104, 9672256, 3745248416)
  | 2 => (217776, 26273104, 9672256, 3745248416)
  | _ => (162545, 17084306, 6749837, 2105725844)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 31) (b.w - 6) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_179_65_28.symm
  | 1, _ => groupStats_208_69_31.symm
  | 2, _ => groupStats_208_69_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 31 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 31 6 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | 1 => ⟨239, 75, 34, 3200000, 269029⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 203, 2, 4186466, 4899454, 44505283195, 44373990134, 0⟩, ⟨1, 213, 2, 4899455, 5573316, 17778844260, 17635409748, 0⟩]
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
  | 1, _ => groupStats_207_69_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 32 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 32 6 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p32

namespace p33
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | 1 => ⟨239, 75, 34, 3200000, 269019⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 205, 2, 4317537, 5132013, 33926083195, 33796102616, 0⟩, ⟨1, 216, 2, 5132014, 5573316, 8370841320, 8227406808, 0⟩]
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
  | 0 => (160341, 16690892, 6655471, 2035500894)
  | 1 => (215280, 25755184, 9558368, 3637779392)
  | _ => (160341, 16690892, 6655471, 2035500894)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 33) (b.w - 6) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_177_65_28.symm
  | 1, _ => groupStats_206_69_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 33 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 33 6 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p33

namespace p34
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | 1 => ⟨239, 75, 34, 3200000, 269028⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 208, 2, 4448608, 5344420, 38361275723, 38227778518, 0⟩, ⟨1, 218, 2, 5344421, 5573316, 0, 0, 0⟩]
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
  | 0 => (159239, 16495838, 6608288, 2000976336)
  | 1 => (214032, 25498096, 9501424, 3584819264)
  | _ => (159239, 16495838, 6608288, 2000976336)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 34) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_176_65_28.symm
  | 1, _ => groupStats_205_69_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 34 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 34 6 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p34

namespace p35
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 3522⟩
  | 1 => ⟨239, 75, 34, 3200000, 269029⟩
  | _ => ⟨323, 109, 54, 4200000, 3522⟩
private def bonds : List AQInterval := [⟨0, 289, 3, 4579679, 5526592, 145797335460, 145202131622, 0⟩, ⟨1, 220, 2, 5526593, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_103_51, Koala7000.Anchor25QCert.UpperLow7040.tailRank_103_51)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_103_51, Koala7000.Anchor25QCert.UpperLow7040.tailRank_103_51)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_103_51.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (654550, 110477016, 43570982, 21873020182)
  | 1 => (212784, 25242256, 9444480, 3532372064)
  | _ => (654550, 110477016, 43570982, 21873020182)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 35) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_288_103_51.symm
  | 1, _ => groupStats_204_69_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 35 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 35 6 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p35

namespace p36
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 309, 3, 4710750, 5573316, 222287579196, 221623108386, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_103_51, Koala7000.Anchor25QCert.UpperLow7040.tailRank_103_51)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_103_51, Koala7000.Anchor25QCert.UpperLow7040.tailRank_103_51)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_103_51.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (651794, 109683288, 43382196, 21644426518)
  | _ => (651794, 109683288, 43382196, 21644426518)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 36) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_287_103_51.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 36 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 36 6 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p36

namespace p37
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 312, 3, 4841821, 5573316, 175986779196, 175326684914, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_103_51, Koala7000.Anchor25QCert.UpperLow7040.tailRank_103_51)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_103_51, Koala7000.Anchor25QCert.UpperLow7040.tailRank_103_51)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_103_51.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (649038, 108892316, 43193410, 21417417554)
  | _ => (649038, 108892316, 43193410, 21417417554)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 37) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_286_103_51.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 37 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 37 6 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p37

namespace p38
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 315, 3, 4972892, 5573316, 194937151990, 194264465662, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_103_51, Koala7000.Anchor25QCert.UpperLow7040.tailRank_103_51)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_103_51, Koala7000.Anchor25QCert.UpperLow7040.tailRank_103_51)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_103_51.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (646282, 108104100, 43004624, 21191987778)
  | _ => (646282, 108104100, 43004624, 21191987778)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 38) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_285_103_51.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 38 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 38 6 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p38

namespace p39
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 317, 3, 5103963, 5573316, 141958361040, 141294275320, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_103_51, Koala7000.Anchor25QCert.UpperLow7040.tailRank_103_51)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_103_51, Koala7000.Anchor25QCert.UpperLow7040.tailRank_103_51)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_103_51.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (643526, 107318640, 42815838, 20968131678)
  | _ => (643526, 107318640, 42815838, 20968131678)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 39) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_284_103_51.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 39 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 39 6 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p39

namespace p40
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 317, 3, 5235034, 5573316, 75321188300, 74674223602, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_103_51, Koala7000.Anchor25QCert.UpperLow7040.tailRank_103_51)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_103_51, Koala7000.Anchor25QCert.UpperLow7040.tailRank_103_51)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_103_51.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (640770, 106535936, 42627052, 20745843742)
  | _ => (640770, 106535936, 42627052, 20745843742)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 40) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_283_103_51.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 40 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 40 6 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p40

namespace p41
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 237, 2, 5366105, 5573316, 41657185870, 41487608114, 0⟩]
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
  | 0, _ => groupStats_198_69_31.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 41 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 41 6 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p41

theorem choose (d : Nat) (hd : 6 - 3 ≤ d) (hdHi : d ≤ 41)
    (hLive : lamStartExact d 6 2031 2600 ≤ 5573316) (hReg : Regular d 6 3) : HasBook d 6 3 := by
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

end Koala7000.Anchor25QCert.RegularTail7040

end BundlePiece2

section BundlePiece3

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularTail7040

namespace R7H1

namespace p6
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 242, 5, 776019, 1374443, 50521561080, 49543280826, 0⟩, ⟨1, 205, 4, 1374444, 1763746, 28975188996, 28649625573, 0⟩, ⟨2, 205, 4, 1763747, 2224594, 0, 0, 0⟩, ⟨2, 172, 1, 2224595, 5573316, 312873419925, 312763114269, 0⟩]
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
  | 0 => (410697, 65156462, 21615118, 12342490678)
  | 1 => (244800, 32555850, 10803500, 5170494750)
  | 2 => (244800, 32555850, 10803500, 5170494750)
  | _ => (410697, 65156462, 21615118, 12342490678)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 6) (b.w - 7) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_278_81_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_233_68_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_233_68_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 6 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 6 7 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p6

namespace p7
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 268861⟩
  | 3 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 246, 5, 907090, 1516913, 29857561080, 28883382630, 0⟩, ⟨1, 209, 4, 1516914, 1898733, 9391188996, 9068055213, 0⟩, ⟨2, 208, 4, 1898734, 2379715, 0, 0, 0⟩, ⟨3, 174, 1, 2379716, 5573316, 308169418455, 308059112799, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_284_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_81_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_81_42)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_81_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_81_42)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_81_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (408975, 64677746, 21522417, 12209407630)
  | 1 => (243576, 32270658, 10748233, 5104045014)
  | 2 => (243576, 32270658, 10748233, 5104045014)
  | 3 => (243576, 32270658, 10748233, 5104045014)
  | _ => (408975, 64677746, 21522417, 12209407630)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 7) (b.w - 7) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_277_81_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_232_68_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_232_68_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_232_68_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2031 2600 5573316 (323, 109, 54, 4200000) 7 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 7 7 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p7

namespace p8
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 268847⟩
  | 3 => ⟨239, 75, 34, 3200000, 1572⟩
  | 4 => ⟨239, 75, 34, 3200000, 268441⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 251, 5, 1038161, 1631345, 9193561080, 8223484434, 0⟩, ⟨1, 213, 4, 1631346, 2006871, 0, 0, 0⟩, ⟨2, 211, 4, 2006872, 2492918, 0, 0, 0⟩, ⟨3, 189, 2, 2492919, 3707868, 146744800600, 146490241049, 0⟩, ⟨4, 246, 3, 3707869, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_284_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_81_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_81_42)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_81_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_81_42)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_81_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (407253, 64200752, 21429716, 12077280292)
  | 1 => (242352, 31986690, 10692966, 5038164438)
  | 2 => (242352, 31986690, 10692966, 5038164438)
  | 3 => (242352, 31986690, 10692966, 5038164438)
  | 4 => (242352, 31986690, 10692966, 5038164438)
  | _ => (407253, 64200752, 21429716, 12077280292)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 8) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_276_81_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_231_68_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_231_68_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_231_68_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_231_68_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 2031 2600 5573316 (323, 109, 54, 4200000) 8 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 8 7 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p8

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 268845⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 206, 4, 1169232, 1704155, 47806809300, 47328170220, 0⟩, ⟨0, 215, 4, 1704156, 2047114, 0, 0, 0⟩, ⟨1, 212, 4, 2047115, 2514941, 0, 0, 0⟩, ⟨2, 206, 3, 2514942, 3116158, 5400686621, 5045485563, 0⟩, ⟨2, 212, 2, 3116159, 5573316, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 9 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 9 7 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 268890⟩
  | 2 => ⟨239, 75, 34, 3200000, 268836⟩
  | 3 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 211, 4, 1300303, 1866525, 28222809300, 27746599860, 0⟩, ⟨1, 206, 4, 1866526, 2253399, 0, 0, 0⟩, ⟨2, 217, 4, 2253400, 2733644, 0, 0, 0⟩, ⟨3, 210, 3, 2733645, 3425048, 0, 0, 0⟩, ⟨3, 213, 2, 3425049, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (239904, 31422426, 10582432, 4908100974)
  | 1 => (239904, 31422426, 10582432, 4908100974)
  | 2 => (239904, 31422426, 10582432, 4908100974)
  | 3 => (239904, 31422426, 10582432, 4908100974)
  | _ => (239904, 31422426, 10582432, 4908100974)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 7) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_229_68_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_229_68_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_229_68_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_229_68_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2031 2600 5573316 (323, 109, 54, 4200000) 10 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 7 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 119670⟩
  | 2 => ⟨239, 75, 34, 3200000, 35678⟩
  | 3 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 215, 4, 1431374, 1999009, 8638809300, 8165029500, 0⟩, ⟨1, 210, 4, 1999010, 2415588, 0, 0, 0⟩, ⟨2, 219, 4, 2415589, 2889718, 0, 0, 0⟩, ⟨3, 213, 3, 2889719, 3590206, 0, 0, 0⟩, ⟨3, 215, 2, 3590207, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (238680, 31142130, 10527165, 4843913190)
  | 1 => (238680, 31142130, 10527165, 4843913190)
  | 2 => (238680, 31142130, 10527165, 4843913190)
  | 3 => (238680, 31142130, 10527165, 4843913190)
  | _ => (238680, 31142130, 10527165, 4843913190)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 7) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_228_68_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_228_68_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_228_68_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_228_68_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2031 2600 5573316 (323, 109, 54, 4200000) 11 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 7 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 276, 5, 1562445, 2075398, 1821144510, 687288690, 0⟩, ⟨1, 200, 3, 2075399, 2500205, 74517833319, 74283616023, 0⟩, ⟨2, 213, 3, 2500206, 2978175, 54581802610, 54337867151, 0⟩, ⟨1, 214, 3, 2978176, 3625953, 0, 0, 0⟩, ⟨1, 216, 2, 3625954, 5573316, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 12 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 7 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 280, 5, 1693516, 2163370, 60361482240, 59036842512, 0⟩, ⟨1, 202, 3, 2163371, 2580949, 57285837726, 57055507854, 0⟩, ⟨2, 215, 3, 2580950, 3051494, 37218606975, 36978558543, 0⟩, ⟨1, 215, 3, 3051495, 3667465, 0, 0, 0⟩, ⟨1, 218, 2, 3667466, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_46, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_46)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_46, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_46)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_93_46.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (556104, 93696568, 33537696, 18706698608)
  | 1 => (236232, 30585210, 10416631, 4717213278)
  | 2 => (236232, 30585210, 10416631, 4717213278)
  | _ => (556104, 93696568, 33537696, 18706698608)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 7) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_292_93_46.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_226_68_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_226_68_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 13 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 7 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 285, 5, 1824587, 2303286, 17046282240, 15727016304, 0⟩, ⟨1, 206, 3, 2303287, 2720364, 63615420120, 63377315400, 0⟩, ⟨2, 222, 3, 2720365, 3207894, 28485789579, 28239918348, 0⟩, ⟨1, 218, 3, 3207895, 3857963, 0, 0, 0⟩, ⟨1, 219, 2, 3857964, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_46, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_46)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_46, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_46)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_93_46.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (553848, 93037816, 33398200, 18514343024)
  | 1 => (235008, 30308586, 10361364, 4654696254)
  | 2 => (235008, 30308586, 10361364, 4654696254)
  | _ => (553848, 93037816, 33398200, 18514343024)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_291_93_46.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_225_68_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_225_68_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 14 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 7 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨323, 109, 54, 4200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 292, 5, 1955658, 2449604, 140056794224, 138395886030, 0⟩, ⟨1, 211, 3, 2449605, 2839915, 51202611349, 50962564505, 0⟩, ⟨1, 225, 3, 2839916, 3341778, 33788176665, 33536520747, 0⟩, ⟨2, 221, 3, 3341779, 4023788, 0, 0, 0⟩, ⟨2, 220, 2, 4023789, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_102_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_102_53)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_102_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_102_53)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_102_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (697632, 124615868, 46106788, 26286067340)
  | 1 => (233784, 30033186, 10306097, 4592731254)
  | 2 => (233784, 30033186, 10306097, 4592731254)
  | _ => (697632, 124615868, 46106788, 26286067340)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 7) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_308_102_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_224_68_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_224_68_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 15 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 7 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 268858⟩
  | 3 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨323, 109, 54, 4200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 296, 5, 2086729, 2616480, 62337107927, 60683546094, 0⟩, ⟨1, 216, 3, 2616481, 3046333, 38850602610, 38608618803, 0⟩, ⟨1, 224, 3, 3046334, 3539165, 0, 0, 0⟩, ⟨2, 225, 3, 3539166, 4272215, 0, 0, 0⟩, ⟨3, 222, 2, 4272216, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_102_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_102_53)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_102_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_102_53)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_102_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (694928, 123783036, 45923358, 26029555084)
  | 1 => (232560, 29759010, 10250830, 4531315830)
  | 2 => (232560, 29759010, 10250830, 4531315830)
  | 3 => (232560, 29759010, 10250830, 4531315830)
  | _ => (694928, 123783036, 45923358, 26029555084)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 7) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_307_102_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_223_68_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_223_68_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_223_68_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2031 2600 5573316 (323, 109, 54, 4200000) 16 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 16 7 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | 3 => ⟨239, 75, 34, 3200000, 268853⟩
  | _ => ⟨323, 109, 54, 4200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 310, 5, 2217800, 2748214, 12780649700, 11131772132, 0⟩, ⟨1, 222, 3, 2748215, 3185736, 28248989579, 28003147726, 0⟩, ⟨2, 217, 3, 3185737, 3703638, 0, 0, 0⟩, ⟨3, 228, 3, 3703639, 4449236, 0, 0, 0⟩, ⟨2, 223, 2, 4449237, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_102_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_102_53)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_102_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_102_53)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_102_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (692224, 122952908, 45739928, 25774705788)
  | 1 => (231336, 29486058, 10195563, 4470447534)
  | 2 => (231336, 29486058, 10195563, 4470447534)
  | 3 => (231336, 29486058, 10195563, 4470447534)
  | _ => (692224, 122952908, 45739928, 25774705788)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 7) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_306_102_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_222_68_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_222_68_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_222_68_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2031 2600 5573316 (323, 109, 54, 4200000) 17 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 7 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | 3 => ⟨239, 75, 34, 3200000, 268854⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 268, 4, 2348871, 2777008, 0, 0, 0⟩, ⟨1, 223, 3, 2777009, 3215294, 29784985260, 29537238204, 0⟩, ⟨2, 217, 3, 3215295, 3707524, 0, 0, 0⟩, ⟨3, 228, 3, 3707525, 4435975, 0, 0, 0⟩, ⟨2, 225, 2, 4435976, 5573316, 79698791610, 79526773098, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_284_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_81_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_81_42)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_81_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_81_42)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_81_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (390033, 59525522, 20502706, 10807813282)
  | 1 => (230112, 29214330, 10140296, 4410123918)
  | 2 => (230112, 29214330, 10140296, 4410123918)
  | 3 => (230112, 29214330, 10140296, 4410123918)
  | _ => (390033, 59525522, 20502706, 10807813282)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 7) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_266_81_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_221_68_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_221_68_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_221_68_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2031 2600 5573316 (323, 109, 54, 4200000) 18 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 18 7 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 268882⟩
  | 3 => ⟨239, 75, 34, 3200000, 269077⟩
  | 4 => ⟨239, 75, 34, 3200000, 269402⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 281, 4, 2479942, 2950462, 89383315608, 88465322583, 0⟩, ⟨1, 222, 3, 2950463, 3423510, 7461802610, 7223712976, 0⟩, ⟨2, 222, 3, 3423511, 4013907, 0, 0, 0⟩, ⟨3, 201, 2, 4013908, 4833715, 55487650140, 55341871740, 0⟩, ⟨4, 169, 1, 4833716, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_300_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_86_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_86_42)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_86_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_86_42)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_86_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (462465, 74607150, 25808084, 14311729560)
  | 1 => (228888, 28943826, 10085029, 4350342534)
  | 2 => (228888, 28943826, 10085029, 4350342534)
  | 3 => (228888, 28943826, 10085029, 4350342534)
  | 4 => (228888, 28943826, 10085029, 4350342534)
  | _ => (462465, 74607150, 25808084, 14311729560)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 7) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_281_86_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_220_68_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_220_68_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_220_68_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_220_68_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 2031 2600 5573316 (323, 109, 54, 4200000) 19 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 19 7 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 268868⟩
  | 3 => ⟨239, 75, 34, 3200000, 269075⟩
  | 4 => ⟨239, 75, 34, 3200000, 269431⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 285, 4, 2611013, 3119491, 58423315608, 57509163558, 0⟩, ⟨1, 226, 3, 3119492, 3565544, 0, 0, 0⟩, ⟨2, 225, 3, 3565545, 4183294, 0, 0, 0⟩, ⟨3, 203, 2, 4183295, 5062927, 43737250140, 43592929524, 0⟩, ⟨4, 169, 1, 5062928, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_300_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_86_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_86_42)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_86_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_86_42)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_86_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (460530, 74063415, 25697488, 14158940025)
  | 1 => (227664, 28674546, 10029762, 4291100934)
  | 2 => (227664, 28674546, 10029762, 4291100934)
  | 3 => (227664, 28674546, 10029762, 4291100934)
  | 4 => (227664, 28674546, 10029762, 4291100934)
  | _ => (460530, 74063415, 25697488, 14158940025)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 7) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_280_86_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_219_68_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_219_68_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_219_68_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_219_68_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 2031 2600 5573316 (323, 109, 54, 4200000) 20 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 7 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 268877⟩
  | 3 => ⟨239, 75, 34, 3200000, 269052⟩
  | 4 => ⟨239, 75, 34, 3200000, 269399⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 292, 4, 2742084, 3254497, 92910132716, 92157294073, 0⟩, ⟨1, 229, 3, 3254498, 3648117, 0, 0, 0⟩, ⟨2, 226, 3, 3648118, 4273417, 0, 0, 0⟩, ⟨3, 205, 2, 4273418, 5167310, 48422044260, 48274808076, 0⟩, ⟨4, 171, 1, 5167311, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_46, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_46)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_46, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_46)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_93_46.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (538056, 88489720, 32421728, 17204428208)
  | 1 => (226440, 28406490, 9974495, 4232396670)
  | 2 => (226440, 28406490, 9974495, 4232396670)
  | 3 => (226440, 28406490, 9974495, 4232396670)
  | 4 => (226440, 28406490, 9974495, 4232396670)
  | _ => (538056, 88489720, 32421728, 17204428208)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_284_93_46.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_218_68_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_218_68_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_218_68_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_218_68_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 2031 2600 5573316 (323, 109, 54, 4200000) 21 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 7 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 179378⟩
  | 2 => ⟨239, 75, 34, 3200000, 119640⟩
  | 3 => ⟨239, 75, 34, 3200000, 35682⟩
  | 4 => ⟨239, 75, 34, 3200000, 23914⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 225, 3, 2873155, 3438893, 11797789579, 11553988703, 0⟩, ⟨1, 221, 3, 3438894, 3923882, 0, 0, 0⟩, ⟨2, 234, 3, 3923883, 4605629, 0, 0, 0⟩, ⟨3, 241, 3, 4605630, 5543690, 0, 0, 0⟩, ⟨4, 246, 3, 5543691, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (225216, 28139658, 9919228, 4174227294)
  | 1 => (225216, 28139658, 9919228, 4174227294)
  | 2 => (225216, 28139658, 9919228, 4174227294)
  | 3 => (225216, 28139658, 9919228, 4174227294)
  | 4 => (225216, 28139658, 9919228, 4174227294)
  | _ => (225216, 28139658, 9919228, 4174227294)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 7) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_217_68_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_217_68_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_217_68_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_217_68_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_217_68_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 2031 2600 5573316 (323, 109, 54, 4200000) 22 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 7 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 79895⟩
  | 2 => ⟨239, 75, 34, 3200000, 269084⟩
  | 3 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 229, 3, 3004226, 3594996, 9416706975, 9061007679, 0⟩, ⟨1, 224, 3, 3594997, 4131159, 0, 0, 0⟩, ⟨2, 202, 2, 4131160, 4919232, 41394853080, 41251990248, 0⟩, ⟨3, 217, 2, 4919233, 5573316, 10790032500, 10642796316, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (223992, 27874050, 9863961, 4116590358)
  | 1 => (223992, 27874050, 9863961, 4116590358)
  | 2 => (223992, 27874050, 9863961, 4116590358)
  | 3 => (223992, 27874050, 9863961, 4116590358)
  | _ => (223992, 27874050, 9863961, 4116590358)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 7) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_216_68_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_216_68_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_216_68_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_216_68_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2031 2600 5573316 (323, 109, 54, 4200000) 23 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 7 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 269084⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 304, 4, 3135297, 3676484, 110634184612, 109744217802, 0⟩, ⟨1, 206, 2, 3676485, 4219892, 100073223681, 99911409657, 0⟩, ⟨2, 203, 2, 4219893, 5028100, 43737250140, 43592929524, 0⟩, ⟨1, 235, 2, 5028101, 5573316, 37797985870, 37628886896, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_102_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_102_53)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_102_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_102_53)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_102_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (673296, 117217724, 44455918, 24036869324)
  | 1 => (222768, 27609666, 9808694, 4059483414)
  | 2 => (222768, 27609666, 9808694, 4059483414)
  | _ => (673296, 117217724, 44455918, 24036869324)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 7) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_299_102_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_215_68_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_215_68_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 24 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 7 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨323, 109, 54, 4200000, 53230⟩
  | 2 => ⟨239, 75, 34, 3200000, 269099⟩
  | 3 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 303, 4, 3266368, 3622321, 29607845001, 28749511548, 0⟩, ⟨1, 279, 3, 3622322, 4098165, 310042489280, 309413426900, 0⟩, ⟨2, 201, 2, 4098166, 4818450, 55487650140, 55341871740, 0⟩, ⟨3, 230, 2, 4818451, 5573316, 58636388735, 58465841902, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_102_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_102_53)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_102_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_102_53)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_102_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_102_53)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_102_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_102_53.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (670592, 116409228, 44272488, 23795129020)
  | 1 => (670592, 116409228, 44272488, 23795129020)
  | 2 => (221544, 27346506, 9753427, 4002904014)
  | 3 => (221544, 27346506, 9753427, 4002904014)
  | _ => (670592, 116409228, 44272488, 23795129020)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 7) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_298_102_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_298_102_53.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_214_68_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_214_68_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2031 2600 5573316 (323, 109, 54, 4200000) 25 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 7 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p25

namespace p26
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨323, 109, 54, 4200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 302, 4, 3397439, 3559887, 23849657150, 22996691137, 0⟩, ⟨1, 312, 4, 3559888, 3971619, 0, 0, 0⟩, ⟨2, 214, 2, 3971620, 4555403, 86018811949, 85854083945, 0⟩, ⟨2, 227, 2, 4555404, 5411522, 67769191610, 67598653114, 0⟩, ⟨2, 241, 2, 5411523, 5573316, 19481180171, 19312091122, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_102_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_102_53)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_102_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_102_53)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_102_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_102_53)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_102_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_102_53.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (667888, 115603436, 44089058, 23555003004)
  | 1 => (667888, 115603436, 44089058, 23555003004)
  | 2 => (220320, 27084570, 9698160, 3946849710)
  | _ => (667888, 115603436, 44089058, 23555003004)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 26) (b.w - 7) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_297_102_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_297_102_53.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_213_68_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 26 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 26 7 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p26

namespace p27
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1572⟩
  | 1 => ⟨323, 109, 54, 4200000, 79625⟩
  | 2 => ⟨239, 75, 34, 3200000, 269067⟩
  | 3 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 311, 4, 3528510, 3821989, 0, 0, 0⟩, ⟨1, 283, 3, 3821990, 4334245, 271226080055, 270597024424, 0⟩, ⟨2, 205, 2, 4334246, 5122362, 31986850140, 31843987308, 0⟩, ⟨3, 235, 2, 5122363, 5573316, 37650785870, 37481705158, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_102_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_102_53)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_102_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_102_53)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_102_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_102_53)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_102_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_102_53.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (665184, 114800348, 43905628, 23316485868)
  | 1 => (665184, 114800348, 43905628, 23316485868)
  | 2 => (219096, 26823858, 9642893, 3891318054)
  | 3 => (219096, 26823858, 9642893, 3891318054)
  | _ => (665184, 114800348, 43905628, 23316485868)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 27) (b.w - 7) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_296_102_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_296_102_53.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_212_68_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_212_68_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2031 2600 5573316 (323, 109, 54, 4200000) 27 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 27 7 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p27

namespace p28
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 316, 4, 3659581, 4116148, 0, 0, 0⟩, ⟨1, 214, 2, 4116149, 4758827, 85967611949, 85802890297, 0⟩, ⟨1, 228, 2, 4758828, 5573316, 53497194494, 53329571566, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_102_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_102_53)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_102_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_102_53)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_102_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (662480, 113999964, 43722198, 23079572204)
  | 1 => (217872, 26564370, 9587626, 3836306598)
  | _ => (662480, 113999964, 43722198, 23079572204)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 28) (b.w - 7) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_295_102_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_211_68_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 28 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 28 7 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p28

namespace p29
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 269084⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 275, 3, 3790652, 4307928, 23932986656, 23525938189, 0⟩, ⟨1, 204, 2, 4307929, 5040127, 29644453080, 29503048032, 0⟩, ⟨2, 234, 2, 5040128, 5573316, 34978788735, 34811176923, 0⟩]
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
  | 0 => (371091, 54581660, 19482995, 9517275880)
  | 1 => (216648, 26306106, 9532359, 3781812894)
  | 2 => (216648, 26306106, 9532359, 3781812894)
  | _ => (371091, 54581660, 19482995, 9517275880)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 29) (b.w - 7) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_255_81_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_210_68_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_210_68_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 29 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 29 7 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p29

namespace p30
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 2262⟩
  | 1 => ⟨323, 109, 54, 4200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨284, 88, 43, 2000000, 2262⟩
private def bonds : List AQInterval := [⟨0, 274, 3, 3921723, 4076765, 22060992608, 21656678677, 0⟩, ⟨1, 293, 3, 4076766, 4652251, 207640840816, 206632612117, 0⟩, ⟨2, 226, 2, 4652252, 5462757, 64898794494, 64729757055, 0⟩, ⟨2, 240, 2, 5462758, 5573316, 16559583015, 16391985495, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_284_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_81_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_81_42)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_102_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_102_53)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_81_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_81_42)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_81_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_102_53.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (369369, 54142550, 19390294, 9405302830)
  | 1 => (657072, 112407308, 43355338, 22610533660)
  | 2 => (215424, 26049066, 9477092, 3727834494)
  | _ => (369369, 54142550, 19390294, 9405302830)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 30) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_254_81_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_293_102_53.symm
  | 2, _ => groupStats_209_68_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 30 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 30 7 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p30

namespace p31
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨323, 109, 54, 4200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 293, 3, 4052794, 4610441, 150638633195, 150077322835, 0⟩, ⟨1, 225, 2, 4610442, 5410750, 62402797386, 62235217731, 0⟩, ⟨2, 320, 3, 5410751, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (830060, 155883420, 58598540, 34510707000)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_46, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_46)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_102_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_102_53)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_46, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_46)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_93_46.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_102_53.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (515496, 82184200, 31026768, 15441849248)
  | 1 => (214200, 25793250, 9421825, 3674368950)
  | 2 => (654368, 111615036, 43171908, 22378397964)
  | _ => (515496, 82184200, 31026768, 15441849248)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 31) (b.w - 7) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_274_93_46.symm
  | 1, _ => groupStats_208_68_33.symm
  | 2, _ => groupStats_292_102_53.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 31 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 31 7 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 297, 3, 4183865, 4876374, 201937329229, 200929639648, 0⟩, ⟨1, 231, 2, 4876375, 5573316, 43743591610, 43576033790, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_102_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_102_53)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_102_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_102_53)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_102_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (651664, 110825468, 42988478, 22147844108)
  | 1 => (212976, 25538658, 9366558, 3621413814)
  | _ => (651664, 110825468, 42988478, 22147844108)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 32) (b.w - 7) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_291_102_53.symm
  | 1, _ => groupStats_207_68_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 32 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 32 7 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p32

namespace p33
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 301, 3, 4314936, 5100273, 179113700380, 178108168176, 0⟩, ⟨0, 315, 3, 5100274, 5573316, 26559179196, 25913209380, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_102_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_102_53)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_102_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_102_53)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_102_53.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (648960, 110038604, 42805048, 21918866684)
  | _ => (648960, 110038604, 42805048, 21918866684)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 33) (b.w - 7) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_290_102_53.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 33 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 33 7 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p33

namespace p34
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 305, 3, 4446007, 5292264, 169924696314, 168920032689, 0⟩, ⟨0, 318, 3, 5292265, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_102_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_102_53)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_102_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_102_53)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_102_53.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (646256, 109254444, 42621618, 21691460284)
  | _ => (646256, 109254444, 42621618, 21691460284)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 34) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_289_102_53.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 34 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 34 7 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p34

namespace p35
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 308, 3, 4577078, 5462298, 132105520447, 131104431635, 0⟩, ⟨0, 320, 3, 5462299, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_102_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_102_53)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_102_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_102_53)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_102_53.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (643552, 108472988, 42438188, 21465619500)
  | _ => (643552, 108472988, 42438188, 21465619500)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 35) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_288_102_53.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 35 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 35 7 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p35

namespace p36
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 311, 3, 4708149, 5573316, 125578361040, 124915823620, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_102_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_102_53)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_102_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_102_53)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_102_53.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (640848, 107694236, 42254758, 21241338924)
  | _ => (640848, 107694236, 42254758, 21241338924)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 36) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_287_102_53.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 36 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 36 7 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p36

namespace p37
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 315, 3, 4839220, 5573316, 86211751990, 85549342801, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_102_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_102_53)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_102_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_102_53)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_102_53.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (638144, 106918188, 42071328, 21018613148)
  | _ => (638144, 106918188, 42071328, 21018613148)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 37) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_286_102_53.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 37 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 37 7 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p37

namespace p38
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 318, 3, 4970291, 5573316, 102243124964, 101568471104, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_102_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_102_53)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_102_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_102_53)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_102_53.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (635440, 106144844, 41887898, 20797436764)
  | _ => (635440, 106144844, 41887898, 20797436764)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 38) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_285_102_53.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 38 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 38 7 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p38

namespace p39
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 319, 3, 5101362, 5573316, 45190342960, 44528226360, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_102_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_102_53)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_102_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_102_53)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_102_53.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (632736, 105374204, 41704468, 20577804364)
  | _ => (632736, 105374204, 41704468, 20577804364)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 39) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_284_102_53.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 39 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 39 7 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p39

namespace p40
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 319, 3, 5232433, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_102_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_102_53)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_102_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_102_53)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_102_53.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (630032, 104606268, 41521038, 20359710540)
  | _ => (630032, 104606268, 41521038, 20359710540)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 40) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_283_102_53.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 40 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 40 7 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p40

namespace p41
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 237, 2, 5363504, 5573316, 21823585870, 21656468720, 0⟩]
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
  | 0, _ => groupStats_198_68_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 41 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 41 7 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p41

theorem choose (d : Nat) (hd : 7 - 1 ≤ d) (hdHi : d ≤ 41)
    (hLive : lamStartExact d 7 2031 2600 ≤ 5573316) (hReg : Regular d 7 1) : HasBook d 7 1 := by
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

end Koala7000.Anchor25QCert.RegularTail7040

end BundlePiece3
