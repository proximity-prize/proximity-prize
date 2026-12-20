import ProximityPrize.SubmissionLower.FirstRated7040EarlyCache
import ProximityPrize.SubmissionLower.FirstRated7040LateRank4_3101_3200_1CacheBundle000
import ProximityPrize.SubmissionLower.FirstRated7040LateRank4_3101_3200_1Core
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle001

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.LateRank4_3101_3200_1

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨381, 122, 59, 4200000, 1848⟩
  | 1 => ⟨239, 75, 34, 3200000, 93211⟩
  | 2 => ⟨239, 75, 34, 3200000, 209230⟩
  | _ => ⟨381, 122, 59, 4200000, 1848⟩
private def bonds : List AQInterval := [⟨0, 362, 10, 1438577, 1979814, 2444490755, 0, 0⟩, ⟨1, 164, 3, 1979815, 4077911, 103381992075, 103207219971, 0⟩, ⟨2, 205, 3, 4077912, 6084920, 0, 0, 0⟩]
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
  | 0 => (1232640, 271182400, 97539050, 70638683200)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1232640, 271182400, 97539050, 70638683200)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_381_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_118_58, tailRank_118_58)
  | 1 => (Koala7000.Anchor25QCert.Early7040.baseRank_71_33, Koala7000.Anchor25QCert.Early7040.tailRank_71_33)
  | 2 => (Koala7000.Anchor25QCert.Early7040.baseRank_71_33, Koala7000.Anchor25QCert.Early7040.tailRank_71_33)
  | _ => (baseRank_118_58, tailRank_118_58)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => rank_eq_118_58.symm
  | 1, _ => Koala7000.Anchor25QCert.Early7040.rank_eq_71_33.symm
  | 2, _ => Koala7000.Anchor25QCert.Early7040.rank_eq_71_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1122888, 239779776, 85978104, 60646806584)
  | 1 => (256581, 33656753, 11780167, 5243962919)
  | 2 => (256581, 33656753, 11780167, 5243962919)
  | _ => (1122888, 239779776, 85978104, 60646806584)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_370_118_58.symm
  | 1, _ => Koala7000.Anchor25QCert.Early7040.groupStats_228_71_33.symm
  | 2, _ => Koala7000.Anchor25QCert.Early7040.groupStats_228_71_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 3101 3200 6084920 (384, 129, 62, 4200000) 11 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 4 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p11


end Koala7000.Anchor25QCert.LateRank4_3101_3200_1
