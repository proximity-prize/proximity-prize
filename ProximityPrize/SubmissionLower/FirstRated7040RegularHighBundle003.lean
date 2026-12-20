import ProximityPrize.SubmissionLower.FirstRated7040RegularHighBundle002
import ProximityPrize.SubmissionLower.FirstRated7040HighRouteCacheBundle000
import ProximityPrize.SubmissionLower.FirstRated7040RegularHighCacheBundle000
import ProximityPrize.SubmissionLower.FirstRated7040RegularHighCacheBundle001
import ProximityPrize.SubmissionLower.FirstRated7040RegularHighCacheBundle002
import ProximityPrize.SubmissionLower.FirstRated7040RegularHighCacheBundle004
import ProximityPrize.SubmissionLower.FirstRated7040RegularHighCacheBundle005
import ProximityPrize.SubmissionLower.FirstRated7040RegularHighCacheBundle006
import ProximityPrize.SubmissionLower.FirstRated7040RegularHighCacheBundle007
import ProximityPrize.SubmissionLower.FirstRated7040RegularHighCacheBundle008
import ProximityPrize.SubmissionLower.FirstRated7040RegularHighCacheBundle009
import ProximityPrize.SubmissionLower.FirstRated7040RegularHighCacheBundle010
import ProximityPrize.SubmissionLower.FirstRated7040RegularHighCacheBundle011
import ProximityPrize.SubmissionLower.FirstRated7040RegularHighCore
import ProximityPrize.SubmissionLower.FirstRated7040RegularTailCacheBundle000
import ProximityPrize.SubmissionLower.FirstRated7040RegularTailCacheBundle005
import ProximityPrize.SubmissionLower.FirstRated7040TailLowCacheBundle000
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle000
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle001
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle004
import ProximityPrize.SubmissionLower.FirstRated7040RegularTailCacheBundle006
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle002
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle005
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle003

section BundlePiece0

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularHigh7040

namespace R13H3

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 225447⟩
  | 2 => ⟨239, 75, 34, 3200000, 225670⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 196, 2, 1279697, 3135668, 47176814897, 46934607999, 0⟩, ⟨1, 202, 2, 3135669, 5962558, 0, 0, 0⟩, ⟨2, 222, 2, 5962559, 6093272, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_31)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_31)
  | 2 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_31)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_31)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_31.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_31.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (203776, 26403584, 8215248, 4110950144)
  | 1 => (203776, 26403584, 8215248, 4110950144)
  | 2 => (203776, 26403584, 8215248, 4110950144)
  | _ => (203776, 26403584, 8215248, 4110950144)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 13) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_229_62_31.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_229_62_31.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_229_62_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 10 13 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 13 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 66961⟩
  | 2 => ⟨239, 75, 34, 3200000, 225674⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 200, 2, 1410768, 3117632, 41298604650, 41057127018, 0⟩, ⟨1, 212, 2, 3117633, 5799864, 0, 0, 0⟩, ⟨2, 220, 2, 5799865, 6093272, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_31)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_31)
  | 2 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_31)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_31)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_31.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_31.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (202752, 26169088, 8173088, 4057250560)
  | 1 => (202752, 26169088, 8173088, 4057250560)
  | 2 => (202752, 26169088, 8173088, 4057250560)
  | _ => (202752, 26169088, 8173088, 4057250560)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 13) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_228_62_31.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_228_62_31.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_228_62_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 11 13 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 13 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 225300⟩
  | 2 => ⟨239, 75, 34, 3200000, 225566⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 204, 2, 1541839, 2898629, 31468204650, 31227946602, 0⟩, ⟨1, 207, 2, 2898630, 5119669, 0, 0, 0⟩, ⟨2, 218, 2, 5119670, 6093272, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_31)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_31)
  | 2 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_31)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_31)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_31.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_31.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (201728, 25935616, 8130928, 4004018944)
  | 1 => (201728, 25935616, 8130928, 4004018944)
  | 2 => (201728, 25935616, 8130928, 4004018944)
  | _ => (201728, 25935616, 8130928, 4004018944)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 13) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_227_62_31.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_227_62_31.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_227_62_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 12 13 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 13 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 225488⟩
  | 2 => ⟨239, 75, 34, 3200000, 225609⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 202, 2, 1672910, 2521454, 21637804650, 21398766186, 0⟩, ⟨1, 193, 2, 2521455, 4961883, 0, 0, 0⟩, ⟨2, 214, 2, 4961884, 6093272, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_31)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_31)
  | 2 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_31)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_31)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_31.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_31.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (200704, 25703168, 8088768, 3951253248)
  | 1 => (200704, 25703168, 8088768, 3951253248)
  | 2 => (200704, 25703168, 8088768, 3951253248)
  | _ => (200704, 25703168, 8088768, 3951253248)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 13) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_226_62_31.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_226_62_31.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_226_62_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 13 13 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 13 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 20053⟩
  | 2 => ⟨239, 75, 34, 3200000, 13493⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 204, 2, 1803981, 2358869, 11807404650, 11569585770, 0⟩, ⟨1, 208, 2, 2358870, 4511557, 0, 0, 0⟩, ⟨2, 214, 2, 4511558, 6093272, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_31)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_31)
  | 2 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_31)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_31)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_31.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_31.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (199680, 25471744, 8046608, 3898951424)
  | 1 => (199680, 25471744, 8046608, 3898951424)
  | 2 => (199680, 25471744, 8046608, 3898951424)
  | _ => (199680, 25471744, 8046608, 3898951424)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 13) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_225_62_31.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_225_62_31.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_225_62_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 14 13 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 13 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 100259⟩
  | 2 => ⟨239, 75, 34, 3200000, 150543⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 206, 2, 1935052, 2313806, 3810777339, 3642508095, 0⟩, ⟨1, 206, 2, 2313807, 4208045, 1977004650, 1740405354, 0⟩, ⟨2, 203, 2, 4208046, 6093272, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_31)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_31)
  | 2 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_31)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_31)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_31.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_31.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (198656, 25241344, 8004448, 3847111424)
  | 1 => (198656, 25241344, 8004448, 3847111424)
  | 2 => (198656, 25241344, 8004448, 3847111424)
  | _ => (198656, 25241344, 8004448, 3847111424)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 13) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_224_62_31.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_224_62_31.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_224_62_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 15 13 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 13 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨377, 112, 54, 4100000, 223477⟩
  | 1 => ⟨239, 75, 34, 3200000, 2353⟩
  | _ => ⟨377, 112, 54, 4100000, 223477⟩
private def bonds : List AQInterval := [⟨0, 310, 3, 2066123, 5468496, 211459458586, 210588841556, 0⟩, ⟨1, 208, 1, 5468497, 6093272, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_112_54, tailRank_112_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_112_54, tailRank_112_54)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_112_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1044890, 225339290, 76041240, 57906843280)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1044890, 225339290, 76041240, 57906843280)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_377_112_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_99_51, Koala7000.Anchor25QCert.UpperLow7040.tailRank_99_51)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_99_51, Koala7000.Anchor25QCert.UpperLow7040.tailRank_99_51)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_99_51.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (796875, 163016825, 51377400, 40002226975)
  | 1 => (197632, 25011968, 7962288, 3795731200)
  | _ => (796875, 163016825, 51377400, 40002226975)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 13) (b.u - 3)
  | 0, _ => groupStats_361_99_51.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_223_62_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 16 13 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 16 13 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨377, 112, 54, 4100000, 223500⟩
  | 1 => ⟨239, 75, 34, 3200000, 2353⟩
  | _ => ⟨377, 112, 54, 4100000, 223500⟩
private def bonds : List AQInterval := [⟨0, 311, 3, 2197194, 5575335, 165367277935, 164508805532, 0⟩, ⟨1, 209, 1, 5575336, 6093272, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_112_54, tailRank_112_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_112_54, tailRank_112_54)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_112_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1044890, 225339290, 76041240, 57906843280)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1044890, 225339290, 76041240, 57906843280)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_377_112_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_99_51, Koala7000.Anchor25QCert.UpperLow7040.tailRank_99_51)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_99_51, Koala7000.Anchor25QCert.UpperLow7040.tailRank_99_51)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_99_51.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (794325, 162096275, 51209525, 39669908425)
  | 1 => (196608, 24783616, 7920128, 3744808704)
  | _ => (794325, 162096275, 51209525, 39669908425)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 13) (b.u - 3)
  | 0, _ => groupStats_360_99_51.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_222_62_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 17 13 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 13 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨377, 112, 54, 4100000, 223484⟩
  | 1 => ⟨239, 75, 34, 3200000, 2353⟩
  | _ => ⟨377, 112, 54, 4100000, 223484⟩
private def bonds : List AQInterval := [⟨0, 314, 3, 2328265, 5653995, 123547277935, 122692854932, 0⟩, ⟨1, 209, 1, 5653996, 6093272, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_112_54, tailRank_112_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_112_54, tailRank_112_54)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_112_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1044890, 225339290, 76041240, 57906843280)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1044890, 225339290, 76041240, 57906843280)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_377_112_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_99_51, Koala7000.Anchor25QCert.UpperLow7040.tailRank_99_51)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_99_51, Koala7000.Anchor25QCert.UpperLow7040.tailRank_99_51)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_99_51.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (791775, 161178275, 51041650, 39339428425)
  | 1 => (195584, 24556288, 7877968, 3694341888)
  | _ => (791775, 161178275, 51041650, 39339428425)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 13) (b.u - 3)
  | 0, _ => groupStats_359_99_51.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_221_62_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 18 13 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 18 13 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨377, 112, 54, 4100000, 223469⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨377, 112, 54, 4100000, 223469⟩
private def bonds : List AQInterval := [⟨0, 317, 3, 2459336, 4507214, 91139865330, 89886576030, 0⟩, ⟨1, 184, 1, 4507215, 6093272, 100207821395, 100124483155, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_112_54, tailRank_112_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_112_54, tailRank_112_54)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_112_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1044890, 225339290, 76041240, 57906843280)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1044890, 225339290, 76041240, 57906843280)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_377_112_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_99_51, Koala7000.Anchor25QCert.UpperLow7040.tailRank_99_51)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_99_51, Koala7000.Anchor25QCert.UpperLow7040.tailRank_99_51)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_99_51.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (789225, 160262825, 50873775, 39010781875)
  | 1 => (194560, 24329984, 7835808, 3644328704)
  | _ => (789225, 160262825, 50873775, 39010781875)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 13) (b.u - 3)
  | 0, _ => groupStats_358_99_51.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_220_62_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 19 13 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 19 13 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 9186⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨360, 122, 59, 4100000, 9186⟩
private def bonds : List AQInterval := [⟨0, 312, 3, 2590407, 4775954, 287096009296, 286119100280, 0⟩, ⟨1, 185, 1, 4775955, 6093272, 93654221395, 93571696211, 0⟩]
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
  | 0 => (baseRank_109_56, tailRank_109_56)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_31)
  | _ => (baseRank_109_56, tailRank_109_56)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 3)
  | 0, _ => rank_eq_109_56.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (882420, 173266940, 62394640, 40283292280)
  | 1 => (193536, 24104704, 7793648, 3594767104)
  | _ => (882420, 173266940, 62394640, 40283292280)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 13) (b.u - 3)
  | 0, _ => groupStats_340_109_56.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_219_62_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 20 13 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 13 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 44551⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨360, 122, 59, 4100000, 44551⟩
private def bonds : List AQInterval := [⟨0, 315, 3, 2721478, 4986015, 236584009296, 235611991320, 0⟩, ⟨1, 186, 1, 4986016, 6093272, 87100621395, 87018909267, 0⟩]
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
  | 0 => (baseRank_109_56, tailRank_109_56)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_31)
  | _ => (baseRank_109_56, tailRank_109_56)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 3)
  | 0, _ => rank_eq_109_56.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (879340, 172219740, 62171340, 39927244280)
  | 1 => (192512, 23880448, 7751488, 3545655040)
  | _ => (879340, 172219740, 62171340, 39927244280)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 13) (b.u - 3)
  | 0, _ => groupStats_339_109_56.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_218_62_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 21 13 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 13 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 20078⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨360, 122, 59, 4100000, 20078⟩
private def bonds : List AQInterval := [⟨0, 311, 3, 2852549, 5162721, 201060544000, 199669043120, 0⟩, ⟨1, 187, 1, 5162722, 6093272, 80547021395, 80466122323, 0⟩]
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
  | 0 => (baseRank_109_56, tailRank_109_56)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_31)
  | _ => (baseRank_109_56, tailRank_109_56)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 3)
  | 0, _ => rank_eq_109_56.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (876260, 171175620, 61948040, 39573287600)
  | 1 => (191488, 23657216, 7709328, 3496990464)
  | _ => (876260, 171175620, 61948040, 39573287600)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 13) (b.u - 3)
  | 0, _ => groupStats_338_109_56.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_217_62_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 22 13 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 13 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 44575⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨360, 122, 59, 4100000, 44575⟩
private def bonds : List AQInterval := [⟨0, 313, 3, 2983620, 5316730, 150548544000, 149161934160, 0⟩, ⟨1, 188, 1, 5316731, 6093272, 73993421395, 73913335379, 0⟩]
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
  | 0 => (baseRank_109_56, tailRank_109_56)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_31)
  | _ => (baseRank_109_56, tailRank_109_56)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 3)
  | 0, _ => rank_eq_109_56.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (873180, 170134580, 61724740, 39221416080)
  | 1 => (190464, 23435008, 7667168, 3448771328)
  | _ => (873180, 170134580, 61724740, 39221416080)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 13) (b.u - 3)
  | 0, _ => groupStats_337_109_56.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_216_62_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 23 13 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 13 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 66624⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨360, 122, 59, 4100000, 66624⟩
private def bonds : List AQInterval := [⟨0, 315, 3, 3114691, 5454211, 100036544000, 98654825200, 0⟩, ⟨1, 189, 1, 5454212, 6093272, 67439821395, 67360548435, 0⟩]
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
  | 0 => (baseRank_109_56, tailRank_109_56)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_31)
  | _ => (baseRank_109_56, tailRank_109_56)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 3)
  | 0, _ => rank_eq_109_56.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (870100, 169096620, 61501440, 38871623560)
  | 1 => (189440, 23213824, 7625008, 3400995584)
  | _ => (870100, 169096620, 61501440, 38871623560)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 13) (b.u - 3)
  | 0, _ => groupStats_336_109_56.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_215_62_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 24 13 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 13 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 13557⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 13557⟩
private def bonds : List AQInterval := [⟨0, 334, 3, 3245762, 4995341, 268990445846, 267871620446, 0⟩, ⟨1, 200, 1, 4995342, 6093272, 113167800869, 113074705957, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1373022, 306366690, 114703302, 80603311488)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1373022, 306366690, 114703302, 80603311488)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_116_59, tailRank_116_59)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_31)
  | _ => (baseRank_116_59, tailRank_116_59)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 3)
  | 0, _ => rank_eq_116_59.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1051262, 218178637, 79106374, 53574487145)
  | 1 => (188416, 22993664, 7582848, 3353661184)
  | _ => (1051262, 218178637, 79106374, 53574487145)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 13) (b.u - 3)
  | 0, _ => groupStats_359_116_59.symm
  | 1, _ => groupStats_214_62_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 25 13 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 13 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p25

namespace p26
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 13560⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 13560⟩
private def bonds : List AQInterval := [⟨0, 334, 3, 3376833, 5362799, 267978245846, 266859516123, 0⟩, ⟨1, 201, 1, 5362800, 6093272, 98163002324, 98072346580, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1373022, 306366690, 114703302, 80603311488)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1373022, 306366690, 114703302, 80603311488)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_116_59, tailRank_116_59)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_31)
  | _ => (baseRank_116_59, tailRank_116_59)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 3)
  | 0, _ => rank_eq_116_59.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1047781, 216928958, 78837747, 53125852384)
  | 1 => (187392, 22774528, 7540688, 3306766080)
  | _ => (1047781, 216928958, 78837747, 53125852384)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 26) (b.w - 13) (b.u - 3)
  | 0, _ => groupStats_358_116_59.symm
  | 1, _ => groupStats_213_62_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 26 13 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 26 13 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p26

namespace p27
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 6312⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 6312⟩
private def bonds : List AQInterval := [⟨0, 334, 3, 3507904, 5610927, 195238483573, 194141607112, 0⟩, ⟨1, 208, 1, 5610928, 6093272, 94658995085, 94565900173, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1373022, 306366690, 114703302, 80603311488)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1373022, 306366690, 114703302, 80603311488)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_116_59, tailRank_116_59)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_31)
  | _ => (baseRank_116_59, tailRank_116_59)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 3)
  | 0, _ => rank_eq_116_59.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1044300, 215682760, 78569120, 52679713500)
  | 1 => (186368, 22556416, 7498528, 3260308224)
  | _ => (1044300, 215682760, 78569120, 52679713500)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 27) (b.w - 13) (b.u - 3)
  | 0, _ => groupStats_357_116_59.symm
  | 1, _ => groupStats_212_62_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 27 13 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 27 13 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p27

namespace p28
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 44555⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 44555⟩
private def bonds : List AQInterval := [⟨0, 337, 3, 3638975, 5799308, 136757683573, 135666334940, 0⟩, ⟨1, 209, 1, 5799309, 6093272, 88105395085, 88013113229, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1373022, 306366690, 114703302, 80603311488)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1373022, 306366690, 114703302, 80603311488)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_116_59, tailRank_116_59)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_31)
  | _ => (baseRank_116_59, tailRank_116_59)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 3)
  | 0, _ => rank_eq_116_59.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1040819, 214440043, 78300493, 52236063531)
  | 1 => (185344, 22339328, 7456368, 3214285568)
  | _ => (1040819, 214440043, 78300493, 52236063531)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 28) (b.w - 13) (b.u - 3)
  | 0, _ => groupStats_356_116_59.symm
  | 1, _ => groupStats_211_62_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 28 13 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 28 13 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p28

namespace p29
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 44555⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 44555⟩
private def bonds : List AQInterval := [⟨0, 339, 3, 3770046, 5971397, 73522496194, 72442135330, 0⟩, ⟨1, 210, 1, 5971398, 6093272, 81551795085, 81460326285, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1373022, 306366690, 114703302, 80603311488)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1373022, 306366690, 114703302, 80603311488)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_116_59, tailRank_116_59)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_31)
  | _ => (baseRank_116_59, tailRank_116_59)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 3)
  | 0, _ => rank_eq_116_59.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1037338, 213200807, 78031866, 51794895515)
  | 1 => (184320, 22123264, 7414208, 3168696064)
  | _ => (1037338, 213200807, 78031866, 51794895515)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 29) (b.w - 13) (b.u - 3)
  | 0, _ => groupStats_355_116_59.symm
  | 1, _ => groupStats_210_62_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 29 13 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 29 13 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p29

namespace p30
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 44560⟩
  | _ => ⟨384, 129, 62, 4200000, 44560⟩
private def bonds : List AQInterval := [⟨0, 340, 3, 3901117, 6093272, 68716280934, 67074516018, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1373022, 306366690, 114703302, 80603311488)
  | _ => (1373022, 306366690, 114703302, 80603311488)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_116_59, tailRank_116_59)
  | _ => (baseRank_116_59, tailRank_116_59)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 3)
  | 0, _ => rank_eq_116_59.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1033857, 211965052, 77763239, 51356202490)
  | _ => (1033857, 211965052, 77763239, 51356202490)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 30) (b.w - 13) (b.u - 3)
  | 0, _ => groupStats_354_116_59.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 30 13 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 30 13 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p30

namespace p31
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 44561⟩
  | _ => ⟨384, 129, 62, 4200000, 44561⟩
private def bonds : List AQInterval := [⟨0, 342, 3, 4032188, 6093272, 10235480934, 8599243846, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1373022, 306366690, 114703302, 80603311488)
  | _ => (1373022, 306366690, 114703302, 80603311488)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_116_59, tailRank_116_59)
  | _ => (baseRank_116_59, tailRank_116_59)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 3)
  | 0, _ => rank_eq_116_59.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1030376, 210732778, 77494612, 50919977494)
  | _ => (1030376, 210732778, 77494612, 50919977494)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 31) (b.w - 13) (b.u - 3)
  | 0, _ => groupStats_353_116_59.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 31 13 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 31 13 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨334, 99, 47, 4100000, 6250⟩
  | _ => ⟨334, 99, 47, 4100000, 6250⟩
private def bonds : List AQInterval := [⟨0, 287, 2, 4163259, 6093272, 159128228221, 158727023594, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_99_47, Koala7000.Anchor25QCert.HighRoute7040.tailRank_99_47)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_99_47, Koala7000.Anchor25QCert.HighRoute7040.tailRank_99_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_99_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (726312, 138728560, 46677192, 31585420808)
  | _ => (726312, 138728560, 46677192, 31585420808)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_334_99_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_86_44, tailRank_86_44)
  | _ => (baseRank_86_44, tailRank_86_44)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 3)
  | 0, _ => rank_eq_86_44.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (503360, 86517420, 28152960, 17787123420)
  | _ => (503360, 86517420, 28152960, 17787123420)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 32) (b.w - 13) (b.u - 3)
  | 0, _ => groupStats_302_86_44.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 32 13 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 32 13 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p32

namespace p33
private def book : Nat → BankSpec
  | 0 => ⟨334, 99, 47, 4100000, 29886⟩
  | _ => ⟨334, 99, 47, 4100000, 29886⟩
private def bonds : List AQInterval := [⟨0, 289, 2, 4294330, 6093272, 165106018082, 164700209446, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_99_47, Koala7000.Anchor25QCert.HighRoute7040.tailRank_99_47)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_99_47, Koala7000.Anchor25QCert.HighRoute7040.tailRank_99_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_99_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (726312, 138728560, 46677192, 31585420808)
  | _ => (726312, 138728560, 46677192, 31585420808)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_334_99_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_86_44, tailRank_86_44)
  | _ => (baseRank_86_44, tailRank_86_44)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 3)
  | 0, _ => rank_eq_86_44.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (501424, 85932748, 28042278, 17610552476)
  | _ => (501424, 85932748, 28042278, 17610552476)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 33) (b.w - 13) (b.u - 3)
  | 0, _ => groupStats_301_86_44.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 33 13 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 33 13 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p33

namespace p34
private def book : Nat → BankSpec
  | 0 => ⟨334, 99, 47, 4100000, 1500⟩
  | _ => ⟨334, 99, 47, 4100000, 1500⟩
private def bonds : List AQInterval := [⟨0, 292, 2, 4425401, 6093272, 113995871658, 113408141652, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_99_47, Koala7000.Anchor25QCert.HighRoute7040.tailRank_99_47)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_99_47, Koala7000.Anchor25QCert.HighRoute7040.tailRank_99_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_99_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (726312, 138728560, 46677192, 31585420808)
  | _ => (726312, 138728560, 46677192, 31585420808)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_334_99_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_86_44, tailRank_86_44)
  | _ => (baseRank_86_44, tailRank_86_44)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 3)
  | 0, _ => rank_eq_86_44.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (499488, 85350012, 27931596, 17435148940)
  | _ => (499488, 85350012, 27931596, 17435148940)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 34) (b.w - 13) (b.u - 3)
  | 0, _ => groupStats_300_86_44.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 34 13 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 34 13 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p34

namespace p35
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 277, 2, 4556472, 6093272, 66219886284, 65848925514, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_87_44, Koala7000.Anchor25QCert.RegularTail7040.tailRank_87_44)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_87_44, Koala7000.Anchor25QCert.RegularTail7040.tailRank_87_44)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_87_44.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (450450, 70281420, 25397790, 12982483470)
  | _ => (450450, 70281420, 25397790, 12982483470)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 35) (b.w - 13) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_270_87_44.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 35 13 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 35 13 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p35

namespace p36
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 278, 2, 4687543, 6093272, 44824691307, 44458379010, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_87_44, Koala7000.Anchor25QCert.RegularTail7040.tailRank_87_44)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_87_44, Koala7000.Anchor25QCert.RegularTail7040.tailRank_87_44)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_87_44.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (448470, 69746820, 25283280, 12838141470)
  | _ => (448470, 69746820, 25283280, 12838141470)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 36) (b.w - 13) (b.u - 3)
  | 0, _ => groupStats_269_87_44.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 36 13 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 36 13 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p36

namespace p37
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 279, 2, 4818614, 6093272, 39455983184, 38924227723, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_87_44, Koala7000.Anchor25QCert.RegularTail7040.tailRank_87_44)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_87_44, Koala7000.Anchor25QCert.RegularTail7040.tailRank_87_44)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_87_44.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (446490, 69214200, 25168770, 12694866690)
  | _ => (446490, 69214200, 25168770, 12694866690)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 37) (b.w - 13) (b.u - 3)
  | 0, _ => groupStats_268_87_44.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 37 13 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 37 13 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p37

namespace p38
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 280, 2, 4949685, 6093272, 20561872896, 20032461486, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_87_44, Koala7000.Anchor25QCert.RegularTail7040.tailRank_87_44)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_87_44, Koala7000.Anchor25QCert.RegularTail7040.tailRank_87_44)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_87_44.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (444510, 68683560, 25054260, 12552655170)
  | _ => (444510, 68683560, 25054260, 12552655170)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 38) (b.w - 13) (b.u - 3)
  | 0, _ => groupStats_267_87_44.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 38 13 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 38 13 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p38

namespace p39
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 282, 2, 5080756, 6093272, 1553872896, 1026819666, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_87_44, Koala7000.Anchor25QCert.RegularTail7040.tailRank_87_44)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_87_44, Koala7000.Anchor25QCert.RegularTail7040.tailRank_87_44)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_87_44.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (442530, 68154900, 24939750, 12411502950)
  | _ => (442530, 68154900, 24939750, 12411502950)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 39) (b.w - 13) (b.u - 3)
  | 0, _ => groupStats_266_87_44.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 39 13 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 39 13 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p39

namespace p40
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 285, 2, 5211827, 6093272, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_87_44, Koala7000.Anchor25QCert.RegularTail7040.tailRank_87_44)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_87_44, Koala7000.Anchor25QCert.RegularTail7040.tailRank_87_44)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_87_44.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (440550, 67628220, 24825240, 12271406070)
  | _ => (440550, 67628220, 24825240, 12271406070)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 40) (b.w - 13) (b.u - 3)
  | 0, _ => groupStats_265_87_44.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 40 13 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 40 13 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p40

namespace p41
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 286, 2, 5342898, 6093272, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_87_44, Koala7000.Anchor25QCert.RegularTail7040.tailRank_87_44)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_87_44, Koala7000.Anchor25QCert.RegularTail7040.tailRank_87_44)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_87_44.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (438570, 67103520, 24710730, 12132360570)
  | _ => (438570, 67103520, 24710730, 12132360570)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 41) (b.w - 13) (b.u - 3)
  | 0, _ => groupStats_264_87_44.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 41 13 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 41 13 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p41

namespace p42
private def book : Nat → BankSpec
  | 0 => ⟨346, 104, 50, 4100000, 2050⟩
  | 1 => ⟨210, 71, 31, 3200000, 881⟩
  | _ => ⟨346, 104, 50, 4100000, 2050⟩
private def bonds : List AQInterval := [⟨0, 304, 2, 5473969, 5931460, 49572025686, 49140722901, 0⟩, ⟨1, 178, 1, 5931461, 6093272, 15001456354, 14942567756, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_104_50, Koala7000.Anchor25QCert.HighRoute7040.tailRank_104_50)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_31)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_104_50, Koala7000.Anchor25QCert.HighRoute7040.tailRank_104_50)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_104_50.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_31.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (827475, 164010220, 55881465, 38701983760)
  | 1 => (230256, 28116160, 10490000, 4050029200)
  | _ => (827475, 164010220, 55881465, 38701983760)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_346_104_50.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_210_71_31.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_91_47, tailRank_91_47)
  | 1 => (baseRank_58_28, tailRank_58_28)
  | _ => (baseRank_91_47, tailRank_91_47)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 3)
  | 0, _ => rank_eq_91_47.symm
  | 1, _ => rank_eq_58_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (561039, 97652135, 33163999, 20246043595)
  | 1 => (125860, 12329785, 4708730, 1422842805)
  | _ => (561039, 97652135, 33163999, 20246043595)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 42) (b.w - 13) (b.u - 3)
  | 0, _ => groupStats_304_91_47.symm
  | 1, _ => groupStats_168_58_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 42 13 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 42 13 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p42

namespace p43
private def book : Nat → BankSpec
  | 0 => ⟨346, 104, 50, 4100000, 2050⟩
  | _ => ⟨346, 104, 50, 4100000, 2050⟩
private def bonds : List AQInterval := [⟨0, 305, 2, 5605040, 6093272, 19383731295, 18957578394, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_104_50, Koala7000.Anchor25QCert.HighRoute7040.tailRank_104_50)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_104_50, Koala7000.Anchor25QCert.HighRoute7040.tailRank_104_50)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_104_50.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (827475, 164010220, 55881465, 38701983760)
  | _ => (827475, 164010220, 55881465, 38701983760)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_346_104_50.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_91_47, tailRank_91_47)
  | _ => (baseRank_91_47, tailRank_91_47)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 3)
  | 0, _ => rank_eq_91_47.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (558877, 96994887, 33033198, 20046240203)
  | _ => (558877, 96994887, 33033198, 20046240203)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 43) (b.w - 13) (b.u - 3)
  | 0, _ => groupStats_303_91_47.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 43 13 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 43 13 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p43

namespace p44
private def book : Nat → BankSpec
  | 0 => ⟨191, 66, 30, 3200000, 2257⟩
  | _ => ⟨191, 66, 30, 3200000, 2257⟩
private def bonds : List AQInterval := [⟨0, 172, 1, 5736111, 6093272, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_66_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_66_30)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_66_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_66_30)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_66_30.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (182373, 20314517, 7742746, 2664654197)
  | _ => (182373, 20314517, 7742746, 2664654197)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.TailLow7040.groupStats_191_66_30.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_53_27, tailRank_53_27)
  | _ => (baseRank_53_27, tailRank_53_27)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 3)
  | 0, _ => rank_eq_53_27.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (91854, 7920738, 3135006, 801767988)
  | _ => (91854, 7920738, 3135006, 801767988)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 44) (b.w - 13) (b.u - 3)
  | 0, _ => groupStats_147_53_27.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 44 13 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 44 13 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p44

theorem choose (d : Nat) (hd : 13 - 3 ≤ d) (hdHi : d ≤ 44)
    (hLive : lamStartExact d 13 2901 3100 ≤ 6093272) (hReg : Regular d 13 3) : HasBook d 13 3 := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => omega
  | 8 => omega
  | 9 => omega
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
  | 42 => exact p42.offer
  | 43 => exact p43.offer
  | 44 => exact p44.offer
  | _ + 45 => omega

end R13H3

end Koala7000.Anchor25QCert.RegularHigh7040

end BundlePiece0

section BundlePiece1

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularHigh7040

namespace R13H4

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 100276⟩
  | 2 => ⟨239, 75, 34, 3200000, 225670⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 193, 2, 1148626, 3024367, 51033251469, 50790566133, 0⟩, ⟨1, 212, 2, 3024368, 5874120, 0, 0, 0⟩, ⟨2, 221, 2, 5874121, 6093272, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_30)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_30)
  | 2 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_30)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_30)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_30.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_30.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (204600, 26613004, 8245008, 4161047044)
  | 1 => (204600, 26613004, 8245008, 4161047044)
  | 2 => (204600, 26613004, 8245008, 4161047044)
  | _ => (204600, 26613004, 8245008, 4161047044)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 13) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_230_62_30.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_230_62_30.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_230_62_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 9 13 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 9 13 4 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 225447⟩
  | 2 => ⟨239, 75, 34, 3200000, 225670⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 196, 2, 1279697, 3135668, 45270274457, 45028304090, 0⟩, ⟨1, 202, 2, 3135669, 5962558, 0, 0, 0⟩, ⟨2, 222, 2, 5962559, 6093272, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_30)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_30)
  | 2 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_30)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_30)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_30.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_30.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (203577, 26377714, 8202910, 4106930344)
  | 1 => (203577, 26377714, 8202910, 4106930344)
  | 2 => (203577, 26377714, 8202910, 4106930344)
  | _ => (203577, 26377714, 8202910, 4106930344)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 13) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_229_62_30.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_229_62_30.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_229_62_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 10 13 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 13 4 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 44745⟩
  | 2 => ⟨239, 75, 34, 3200000, 225674⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 200, 2, 1410768, 3117632, 39397804650, 39156562836, 0⟩, ⟨1, 212, 2, 3117633, 5799864, 0, 0, 0⟩, ⟨2, 220, 2, 5799865, 6093272, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_30)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_30)
  | 2 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_30)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_30)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_30.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_30.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (202554, 26143447, 8160812, 4053283201)
  | 1 => (202554, 26143447, 8160812, 4053283201)
  | 2 => (202554, 26143447, 8160812, 4053283201)
  | _ => (202554, 26143447, 8160812, 4053283201)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 13) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_228_62_30.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_228_62_30.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_228_62_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 11 13 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 13 4 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 225300⟩
  | 2 => ⟨239, 75, 34, 3200000, 225566⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 204, 2, 1541839, 2898629, 29577004650, 29336981229, 0⟩, ⟨1, 207, 2, 2898630, 5119669, 0, 0, 0⟩, ⟨2, 218, 2, 5119670, 6093272, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_30)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_30)
  | 2 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_30)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_30)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_30.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_30.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (201531, 25910203, 8118714, 4000103569)
  | 1 => (201531, 25910203, 8118714, 4000103569)
  | 2 => (201531, 25910203, 8118714, 4000103569)
  | _ => (201531, 25910203, 8118714, 4000103569)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 13) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_227_62_30.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_227_62_30.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_227_62_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 12 13 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 13 4 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 225488⟩
  | 2 => ⟨239, 75, 34, 3200000, 225609⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 202, 2, 1672910, 2521454, 19756204650, 19517399622, 0⟩, ⟨1, 193, 2, 2521455, 4961883, 0, 0, 0⟩, ⟨2, 214, 2, 4961884, 6093272, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_30)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_30)
  | 2 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_30)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_30)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_30.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_30.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (200508, 25677982, 8076616, 3947389402)
  | 1 => (200508, 25677982, 8076616, 3947389402)
  | 2 => (200508, 25677982, 8076616, 3947389402)
  | _ => (200508, 25677982, 8076616, 3947389402)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 13) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_226_62_30.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_226_62_30.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_226_62_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 13 13 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 13 4 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 20053⟩
  | 2 => ⟨239, 75, 34, 3200000, 225743⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 204, 2, 1803981, 2358869, 9935404650, 9697818015, 0⟩, ⟨1, 208, 2, 2358870, 4511557, 0, 0, 0⟩, ⟨2, 202, 2, 4511558, 6093272, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_30)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_30)
  | 2 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_30)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_30)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_30.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_30.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (199485, 25446784, 8034518, 3895138654)
  | 1 => (199485, 25446784, 8034518, 3895138654)
  | 2 => (199485, 25446784, 8034518, 3895138654)
  | _ => (199485, 25446784, 8034518, 3895138654)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 13) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_225_62_30.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_225_62_30.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_225_62_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 14 13 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 13 4 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 100259⟩
  | 2 => ⟨239, 75, 34, 3200000, 150543⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 206, 2, 1935052, 2313806, 2485977339, 2317872453, 0⟩, ⟨1, 206, 2, 2313807, 4208045, 114604650, 0, 0⟩, ⟨2, 203, 2, 4208046, 6093272, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_30)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_30)
  | 2 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_30)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_30)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_30.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_30.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (198462, 25216609, 7992420, 3843349279)
  | 1 => (198462, 25216609, 7992420, 3843349279)
  | 2 => (198462, 25216609, 7992420, 3843349279)
  | _ => (198462, 25216609, 7992420, 3843349279)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 13) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_224_62_30.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_224_62_30.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_224_62_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 15 13 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 13 4 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨377, 112, 54, 4100000, 223477⟩
  | 1 => ⟨239, 75, 34, 3200000, 2353⟩
  | _ => ⟨377, 112, 54, 4100000, 223477⟩
private def bonds : List AQInterval := [⟨0, 310, 3, 2066123, 5470759, 211459458586, 210588841556, 0⟩, ⟨1, 208, 1, 5470760, 6093272, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_112_54, tailRank_112_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_112_54, tailRank_112_54)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_112_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1044890, 225339290, 76041240, 57906843280)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1044890, 225339290, 76041240, 57906843280)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_377_112_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_99_50, Koala7000.Anchor25QCert.UpperLow7040.tailRank_99_50)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_30)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_99_50, Koala7000.Anchor25QCert.UpperLow7040.tailRank_99_50)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_99_50.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (796875, 163016825, 51377400, 40002226975)
  | 1 => (197439, 24987457, 7950322, 3792019231)
  | _ => (796875, 163016825, 51377400, 40002226975)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 13) (b.u - 4)
  | 0, _ => groupStats_361_99_50.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_223_62_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 16 13 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 16 13 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨377, 112, 54, 4100000, 223480⟩
  | 1 => ⟨239, 75, 34, 3200000, 2353⟩
  | _ => ⟨377, 112, 54, 4100000, 223480⟩
private def bonds : List AQInterval := [⟨0, 312, 3, 2197194, 5569959, 167486968255, 166624447643, 0⟩, ⟨1, 209, 1, 5569960, 6093272, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_112_54, tailRank_112_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_112_54, tailRank_112_54)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_112_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1044890, 225339290, 76041240, 57906843280)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1044890, 225339290, 76041240, 57906843280)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_377_112_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_99_50, Koala7000.Anchor25QCert.UpperLow7040.tailRank_99_50)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_30)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_99_50, Koala7000.Anchor25QCert.UpperLow7040.tailRank_99_50)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_99_50.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (794325, 162096275, 51209525, 39669908425)
  | 1 => (196416, 24759328, 7908224, 3741146464)
  | _ => (794325, 162096275, 51209525, 39669908425)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 13) (b.u - 4)
  | 0, _ => groupStats_360_99_50.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_222_62_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 17 13 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 13 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨377, 112, 54, 4100000, 223484⟩
  | 1 => ⟨239, 75, 34, 3200000, 2353⟩
  | _ => ⟨377, 112, 54, 4100000, 223484⟩
private def bonds : List AQInterval := [⟨0, 314, 3, 2328265, 5625147, 123547277935, 122692854932, 0⟩, ⟨1, 209, 1, 5625148, 6093272, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_112_54, tailRank_112_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_112_54, tailRank_112_54)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_112_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1044890, 225339290, 76041240, 57906843280)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1044890, 225339290, 76041240, 57906843280)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_377_112_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_99_50, Koala7000.Anchor25QCert.UpperLow7040.tailRank_99_50)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_30)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_99_50, Koala7000.Anchor25QCert.UpperLow7040.tailRank_99_50)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_99_50.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (791775, 161178275, 51041650, 39339428425)
  | 1 => (195393, 24532222, 7866126, 3690728932)
  | _ => (791775, 161178275, 51041650, 39339428425)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 13) (b.u - 4)
  | 0, _ => groupStats_359_99_50.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_221_62_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 18 13 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 18 13 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨377, 112, 54, 4100000, 223469⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨377, 112, 54, 4100000, 223469⟩
private def bonds : List AQInterval := [⟨0, 317, 3, 2459336, 4507214, 91139865330, 89886576030, 0⟩, ⟨1, 184, 1, 4507215, 6093272, 99551821395, 99468564540, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_112_54, tailRank_112_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_112_54, tailRank_112_54)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_112_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1044890, 225339290, 76041240, 57906843280)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1044890, 225339290, 76041240, 57906843280)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_377_112_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_99_50, Koala7000.Anchor25QCert.UpperLow7040.tailRank_99_50)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_30)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_99_50, Koala7000.Anchor25QCert.UpperLow7040.tailRank_99_50)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_99_50.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (789225, 160262825, 50873775, 39010781875)
  | 1 => (194370, 24306139, 7824028, 3640764589)
  | _ => (789225, 160262825, 50873775, 39010781875)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 13) (b.u - 4)
  | 0, _ => groupStats_358_99_50.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_220_62_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 19 13 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 19 13 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 9186⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨360, 122, 59, 4100000, 9186⟩
private def bonds : List AQInterval := [⟨0, 312, 3, 2590407, 4775954, 287096009296, 286119100280, 0⟩, ⟨1, 185, 1, 4775955, 6093272, 93004621395, 92922176802, 0⟩]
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
  | 0 => (baseRank_109_55, tailRank_109_55)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_30)
  | _ => (baseRank_109_55, tailRank_109_55)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 4)
  | 0, _ => rank_eq_109_55.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (882420, 173266940, 62394640, 40283292280)
  | 1 => (193347, 24081079, 7781930, 3591251389)
  | _ => (882420, 173266940, 62394640, 40283292280)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 13) (b.u - 4)
  | 0, _ => groupStats_340_109_55.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_219_62_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 20 13 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 13 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 44551⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨360, 122, 59, 4100000, 44551⟩
private def bonds : List AQInterval := [⟨0, 315, 3, 2721478, 4986015, 236584009296, 235611991320, 0⟩, ⟨1, 186, 1, 4986016, 6093272, 86457421395, 86375789064, 0⟩]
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
  | 0 => (baseRank_109_55, tailRank_109_55)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_30)
  | _ => (baseRank_109_55, tailRank_109_55)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 4)
  | 0, _ => rank_eq_109_55.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (879340, 172219740, 62171340, 39927244280)
  | 1 => (192324, 23857042, 7739832, 3542187286)
  | _ => (879340, 172219740, 62171340, 39927244280)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 13) (b.u - 4)
  | 0, _ => groupStats_339_109_55.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_218_62_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 21 13 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 13 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 20078⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨360, 122, 59, 4100000, 20078⟩
private def bonds : List AQInterval := [⟨0, 311, 3, 2852549, 5162721, 201060544000, 199669043120, 0⟩, ⟨1, 187, 1, 5162722, 6093272, 79910221395, 79829401326, 0⟩]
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
  | 0 => (baseRank_109_55, tailRank_109_55)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_30)
  | _ => (baseRank_109_55, tailRank_109_55)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 4)
  | 0, _ => rank_eq_109_55.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (876260, 171175620, 61948040, 39573287600)
  | 1 => (191301, 23634028, 7697734, 3493570234)
  | _ => (876260, 171175620, 61948040, 39573287600)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 13) (b.u - 4)
  | 0, _ => groupStats_338_109_55.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_217_62_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 22 13 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 13 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 44575⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨360, 122, 59, 4100000, 44575⟩
private def bonds : List AQInterval := [⟨0, 313, 3, 2983620, 5316730, 150548544000, 149161934160, 0⟩, ⟨1, 188, 1, 5316731, 6093272, 73363021395, 73283013588, 0⟩]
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
  | 0 => (baseRank_109_55, tailRank_109_55)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_30)
  | _ => (baseRank_109_55, tailRank_109_55)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 4)
  | 0, _ => rank_eq_109_55.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (873180, 170134580, 61724740, 39221416080)
  | 1 => (190278, 23412037, 7655636, 3445398187)
  | _ => (873180, 170134580, 61724740, 39221416080)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 13) (b.u - 4)
  | 0, _ => groupStats_337_109_55.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_216_62_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 23 13 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 13 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 66624⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨360, 122, 59, 4100000, 66624⟩
private def bonds : List AQInterval := [⟨0, 315, 3, 3114691, 5454211, 100036544000, 98654825200, 0⟩, ⟨1, 189, 1, 5454212, 6093272, 66815821395, 66736625850, 0⟩]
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
  | 0 => (baseRank_109_55, tailRank_109_55)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_30)
  | _ => (baseRank_109_55, tailRank_109_55)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 4)
  | 0, _ => rank_eq_109_55.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (870100, 169096620, 61501440, 38871623560)
  | 1 => (189255, 23191069, 7613538, 3397669099)
  | _ => (870100, 169096620, 61501440, 38871623560)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 13) (b.u - 4)
  | 0, _ => groupStats_336_109_55.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_215_62_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 24 13 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 13 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 20078⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 20078⟩
private def bonds : List AQInterval := [⟨0, 335, 3, 3245762, 5056419, 273845633319, 272721375768, 0⟩, ⟨1, 200, 1, 5056420, 6093272, 103996602324, 103905222849, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1373022, 306366690, 114703302, 80603311488)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1373022, 306366690, 114703302, 80603311488)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_116_58, tailRank_116_58)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_30)
  | _ => (baseRank_116_58, tailRank_116_58)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 4)
  | 0, _ => rank_eq_116_58.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1051262, 218178637, 79106374, 53574487145)
  | 1 => (188232, 22971124, 7571440, 3350380924)
  | _ => (1051262, 218178637, 79106374, 53574487145)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 13) (b.u - 4)
  | 0, _ => groupStats_359_116_58.symm
  | 1, _ => groupStats_214_62_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 25 13 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 13 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p25

namespace p26
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 29868⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 29868⟩
private def bonds : List AQInterval := [⟨0, 335, 3, 3376833, 5387787, 272724233319, 271600081767, 0⟩, ⟨1, 201, 1, 5387788, 6093272, 89020603782, 88931661093, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1373022, 306366690, 114703302, 80603311488)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1373022, 306366690, 114703302, 80603311488)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_116_58, tailRank_116_58)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_30)
  | _ => (baseRank_116_58, tailRank_116_58)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 4)
  | 0, _ => rank_eq_116_58.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1047781, 216928958, 78837747, 53125852384)
  | 1 => (187209, 22752202, 7529342, 3303531616)
  | _ => (1047781, 216928958, 78837747, 53125852384)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 26) (b.w - 13) (b.u - 4)
  | 0, _ => groupStats_358_116_58.symm
  | 1, _ => groupStats_213_62_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 26 13 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 26 13 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p26

namespace p27
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 6312⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 6312⟩
private def bonds : List AQInterval := [⟨0, 334, 3, 3507904, 5618484, 195238483573, 194141607112, 0⟩, ⟨1, 208, 1, 5618485, 6093272, 93926195085, 93833191086, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1373022, 306366690, 114703302, 80603311488)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1373022, 306366690, 114703302, 80603311488)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_116_58, tailRank_116_58)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_30)
  | _ => (baseRank_116_58, tailRank_116_58)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 4)
  | 0, _ => rank_eq_116_58.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1044300, 215682760, 78569120, 52679713500)
  | 1 => (186186, 22534303, 7487244, 3257119129)
  | _ => (1044300, 215682760, 78569120, 52679713500)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 27) (b.w - 13) (b.u - 4)
  | 0, _ => groupStats_357_116_58.symm
  | 1, _ => groupStats_212_62_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 27 13 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 27 13 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p27

namespace p28
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 44555⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 44555⟩
private def bonds : List AQInterval := [⟨0, 337, 3, 3638975, 5810414, 136757683573, 135666334940, 0⟩, ⟨1, 209, 1, 5810415, 6093272, 87378995085, 87286803348, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1373022, 306366690, 114703302, 80603311488)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1373022, 306366690, 114703302, 80603311488)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_116_58, tailRank_116_58)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_30)
  | _ => (baseRank_116_58, tailRank_116_58)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 4)
  | 0, _ => rank_eq_116_58.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1040819, 214440043, 78300493, 52236063531)
  | 1 => (185163, 22317427, 7445146, 3211141417)
  | _ => (1040819, 214440043, 78300493, 52236063531)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 28) (b.w - 13) (b.u - 4)
  | 0, _ => groupStats_356_116_58.symm
  | 1, _ => groupStats_211_62_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 28 13 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 28 13 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p28

namespace p29
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 44555⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 44555⟩
private def bonds : List AQInterval := [⟨0, 339, 3, 3770046, 5977784, 73522496194, 72442135330, 0⟩, ⟨1, 210, 1, 5977785, 6093272, 80831795085, 80740415610, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1373022, 306366690, 114703302, 80603311488)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1373022, 306366690, 114703302, 80603311488)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_116_58, tailRank_116_58)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_30)
  | _ => (baseRank_116_58, tailRank_116_58)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 4)
  | 0, _ => rank_eq_116_58.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1037338, 213200807, 78031866, 51794895515)
  | 1 => (184140, 22101574, 7403048, 3165596434)
  | _ => (1037338, 213200807, 78031866, 51794895515)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 29) (b.w - 13) (b.u - 4)
  | 0, _ => groupStats_355_116_58.symm
  | 1, _ => groupStats_210_62_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 29 13 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 29 13 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p29

namespace p30
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 44560⟩
  | _ => ⟨384, 129, 62, 4200000, 44560⟩
private def bonds : List AQInterval := [⟨0, 340, 3, 3901117, 6093272, 68716280934, 67074516018, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1373022, 306366690, 114703302, 80603311488)
  | _ => (1373022, 306366690, 114703302, 80603311488)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_116_58, tailRank_116_58)
  | _ => (baseRank_116_58, tailRank_116_58)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 4)
  | 0, _ => rank_eq_116_58.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1033857, 211965052, 77763239, 51356202490)
  | _ => (1033857, 211965052, 77763239, 51356202490)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 30) (b.w - 13) (b.u - 4)
  | 0, _ => groupStats_354_116_58.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 30 13 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 30 13 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p30

namespace p31
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 44561⟩
  | _ => ⟨384, 129, 62, 4200000, 44561⟩
private def bonds : List AQInterval := [⟨0, 342, 3, 4032188, 6093272, 10235480934, 8599243846, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1373022, 306366690, 114703302, 80603311488)
  | _ => (1373022, 306366690, 114703302, 80603311488)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_116_58, tailRank_116_58)
  | _ => (baseRank_116_58, tailRank_116_58)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 4)
  | 0, _ => rank_eq_116_58.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1030376, 210732778, 77494612, 50919977494)
  | _ => (1030376, 210732778, 77494612, 50919977494)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 31) (b.w - 13) (b.u - 4)
  | 0, _ => groupStats_353_116_58.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 31 13 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 31 13 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨334, 99, 47, 4100000, 6250⟩
  | _ => ⟨334, 99, 47, 4100000, 6250⟩
private def bonds : List AQInterval := [⟨0, 287, 2, 4163259, 6093272, 159128228221, 158727023594, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_99_47, Koala7000.Anchor25QCert.HighRoute7040.tailRank_99_47)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_99_47, Koala7000.Anchor25QCert.HighRoute7040.tailRank_99_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_99_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (726312, 138728560, 46677192, 31585420808)
  | _ => (726312, 138728560, 46677192, 31585420808)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_334_99_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_86_43, tailRank_86_43)
  | _ => (baseRank_86_43, tailRank_86_43)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 4)
  | 0, _ => rank_eq_86_43.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (503360, 86517420, 28152960, 17787123420)
  | _ => (503360, 86517420, 28152960, 17787123420)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 32) (b.w - 13) (b.u - 4)
  | 0, _ => groupStats_302_86_43.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 32 13 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 32 13 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p32

namespace p33
private def book : Nat → BankSpec
  | 0 => ⟨334, 99, 47, 4100000, 29886⟩
  | _ => ⟨334, 99, 47, 4100000, 29886⟩
private def bonds : List AQInterval := [⟨0, 289, 2, 4294330, 6093272, 165106018082, 164700209446, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_99_47, Koala7000.Anchor25QCert.HighRoute7040.tailRank_99_47)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_99_47, Koala7000.Anchor25QCert.HighRoute7040.tailRank_99_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_99_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (726312, 138728560, 46677192, 31585420808)
  | _ => (726312, 138728560, 46677192, 31585420808)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_334_99_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_86_43, tailRank_86_43)
  | _ => (baseRank_86_43, tailRank_86_43)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 4)
  | 0, _ => rank_eq_86_43.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (501424, 85932748, 28042278, 17610552476)
  | _ => (501424, 85932748, 28042278, 17610552476)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 33) (b.w - 13) (b.u - 4)
  | 0, _ => groupStats_301_86_43.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 33 13 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 33 13 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p33

namespace p34
private def book : Nat → BankSpec
  | 0 => ⟨334, 99, 47, 4100000, 1500⟩
  | _ => ⟨334, 99, 47, 4100000, 1500⟩
private def bonds : List AQInterval := [⟨0, 292, 2, 4425401, 6093272, 113995871658, 113408141652, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_99_47, Koala7000.Anchor25QCert.HighRoute7040.tailRank_99_47)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_99_47, Koala7000.Anchor25QCert.HighRoute7040.tailRank_99_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_99_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (726312, 138728560, 46677192, 31585420808)
  | _ => (726312, 138728560, 46677192, 31585420808)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_334_99_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_86_43, tailRank_86_43)
  | _ => (baseRank_86_43, tailRank_86_43)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 4)
  | 0, _ => rank_eq_86_43.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (499488, 85350012, 27931596, 17435148940)
  | _ => (499488, 85350012, 27931596, 17435148940)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 34) (b.w - 13) (b.u - 4)
  | 0, _ => groupStats_300_86_43.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 34 13 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 34 13 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p34

namespace p35
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 277, 2, 4556472, 6093272, 66219886284, 65848925514, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_87_43, Koala7000.Anchor25QCert.RegularTail7040.tailRank_87_43)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_87_43, Koala7000.Anchor25QCert.RegularTail7040.tailRank_87_43)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_87_43.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (450450, 70281420, 25397790, 12982483470)
  | _ => (450450, 70281420, 25397790, 12982483470)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 35) (b.w - 13) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_270_87_43.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 35 13 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 35 13 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p35

namespace p36
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 278, 2, 4687543, 6093272, 44824691307, 44458379010, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_87_43, Koala7000.Anchor25QCert.RegularTail7040.tailRank_87_43)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_87_43, Koala7000.Anchor25QCert.RegularTail7040.tailRank_87_43)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_87_43.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (448470, 69746820, 25283280, 12838141470)
  | _ => (448470, 69746820, 25283280, 12838141470)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 36) (b.w - 13) (b.u - 4)
  | 0, _ => groupStats_269_87_43.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 36 13 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 36 13 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p36

namespace p37
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 279, 2, 4818614, 6093272, 39455983184, 38924227723, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_87_43, Koala7000.Anchor25QCert.RegularTail7040.tailRank_87_43)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_87_43, Koala7000.Anchor25QCert.RegularTail7040.tailRank_87_43)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_87_43.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (446490, 69214200, 25168770, 12694866690)
  | _ => (446490, 69214200, 25168770, 12694866690)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 37) (b.w - 13) (b.u - 4)
  | 0, _ => groupStats_268_87_43.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 37 13 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 37 13 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p37

namespace p38
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 280, 2, 4949685, 6093272, 20561872896, 20032461486, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_87_43, Koala7000.Anchor25QCert.RegularTail7040.tailRank_87_43)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_87_43, Koala7000.Anchor25QCert.RegularTail7040.tailRank_87_43)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_87_43.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (444510, 68683560, 25054260, 12552655170)
  | _ => (444510, 68683560, 25054260, 12552655170)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 38) (b.w - 13) (b.u - 4)
  | 0, _ => groupStats_267_87_43.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 38 13 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 38 13 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p38

namespace p39
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 282, 2, 5080756, 6093272, 1553872896, 1026819666, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_87_43, Koala7000.Anchor25QCert.RegularTail7040.tailRank_87_43)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_87_43, Koala7000.Anchor25QCert.RegularTail7040.tailRank_87_43)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_87_43.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (442530, 68154900, 24939750, 12411502950)
  | _ => (442530, 68154900, 24939750, 12411502950)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 39) (b.w - 13) (b.u - 4)
  | 0, _ => groupStats_266_87_43.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 39 13 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 39 13 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p39

namespace p40
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 285, 2, 5211827, 6093272, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_87_43, Koala7000.Anchor25QCert.RegularTail7040.tailRank_87_43)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_87_43, Koala7000.Anchor25QCert.RegularTail7040.tailRank_87_43)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_87_43.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (440550, 67628220, 24825240, 12271406070)
  | _ => (440550, 67628220, 24825240, 12271406070)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 40) (b.w - 13) (b.u - 4)
  | 0, _ => groupStats_265_87_43.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 40 13 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 40 13 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p40

namespace p41
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 286, 2, 5342898, 6093272, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_87_43, Koala7000.Anchor25QCert.RegularTail7040.tailRank_87_43)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_87_43, Koala7000.Anchor25QCert.RegularTail7040.tailRank_87_43)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_87_43.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (438570, 67103520, 24710730, 12132360570)
  | _ => (438570, 67103520, 24710730, 12132360570)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 41) (b.w - 13) (b.u - 4)
  | 0, _ => groupStats_264_87_43.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 41 13 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 41 13 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p41

namespace p42
private def book : Nat → BankSpec
  | 0 => ⟨346, 104, 50, 4100000, 2050⟩
  | 1 => ⟨210, 71, 31, 3200000, 881⟩
  | _ => ⟨346, 104, 50, 4100000, 2050⟩
private def bonds : List AQInterval := [⟨0, 304, 2, 5473969, 5931460, 49572025686, 49140722901, 0⟩, ⟨1, 178, 1, 5931461, 6093272, 13417456354, 13358764271, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_104_50, Koala7000.Anchor25QCert.HighRoute7040.tailRank_104_50)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_31)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_104_50, Koala7000.Anchor25QCert.HighRoute7040.tailRank_104_50)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_104_50.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_31.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (827475, 164010220, 55881465, 38701983760)
  | 1 => (230256, 28116160, 10490000, 4050029200)
  | _ => (827475, 164010220, 55881465, 38701983760)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_346_104_50.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_210_71_31.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_91_46, Koala7000.Anchor25QCert.RegularTail7040.tailRank_91_46)
  | 1 => (baseRank_58_27, tailRank_58_27)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_91_46, Koala7000.Anchor25QCert.RegularTail7040.tailRank_91_46)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_91_46.symm
  | 1, _ => rank_eq_58_27.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (561039, 97652135, 33163999, 20246043595)
  | 1 => (125440, 12288416, 4684792, 1418081952)
  | _ => (561039, 97652135, 33163999, 20246043595)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 42) (b.w - 13) (b.u - 4)
  | 0, _ => groupStats_304_91_46.symm
  | 1, _ => groupStats_168_58_27.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 42 13 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 42 13 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p42

namespace p43
private def book : Nat → BankSpec
  | 0 => ⟨346, 104, 50, 4100000, 2050⟩
  | 1 => ⟨210, 71, 31, 4200000, 538⟩
  | _ => ⟨346, 104, 50, 4100000, 2050⟩
private def bonds : List AQInterval := [⟨0, 306, 2, 5605040, 5875097, 22979425686, 22550697843, 0⟩, ⟨1, 183, 1, 5875098, 6093272, 37136248584, 37072626158, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_104_50, Koala7000.Anchor25QCert.HighRoute7040.tailRank_104_50)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_31)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_104_50, Koala7000.Anchor25QCert.HighRoute7040.tailRank_104_50)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_104_50.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_31.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (827475, 164010220, 55881465, 38701983760)
  | 1 => (230256, 28116160, 10490000, 4050029200)
  | _ => (827475, 164010220, 55881465, 38701983760)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_346_104_50.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_210_71_31.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_91_46, Koala7000.Anchor25QCert.RegularTail7040.tailRank_91_46)
  | 1 => (baseRank_58_27, tailRank_58_27)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_91_46, Koala7000.Anchor25QCert.RegularTail7040.tailRank_91_46)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_91_46.symm
  | 1, _ => rank_eq_58_27.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (558877, 96994887, 33033198, 20046240203)
  | 1 => (124544, 12137888, 4650366, 1392793248)
  | _ => (558877, 96994887, 33033198, 20046240203)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 43) (b.w - 13) (b.u - 4)
  | 0, _ => groupStats_303_91_46.symm
  | 1, _ => groupStats_167_58_27.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 43 13 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 43 13 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p43

namespace p44
private def book : Nat → BankSpec
  | 0 => ⟨191, 66, 30, 3200000, 2257⟩
  | _ => ⟨191, 66, 30, 3200000, 2257⟩
private def bonds : List AQInterval := [⟨0, 172, 1, 5736111, 6093272, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_66_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_66_30)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_66_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_66_30)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_66_30.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (182373, 20314517, 7742746, 2664654197)
  | _ => (182373, 20314517, 7742746, 2664654197)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.TailLow7040.groupStats_191_66_30.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_53_26, tailRank_53_26)
  | _ => (baseRank_53_26, tailRank_53_26)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 4)
  | 0, _ => rank_eq_53_26.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (91854, 7920738, 3135006, 801767988)
  | _ => (91854, 7920738, 3135006, 801767988)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 44) (b.w - 13) (b.u - 4)
  | 0, _ => groupStats_147_53_26.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 44 13 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 44 13 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p44

theorem choose (d : Nat) (hd : 13 - 4 ≤ d) (hdHi : d ≤ 44)
    (hLive : lamStartExact d 13 2901 3100 ≤ 6093272) (hReg : Regular d 13 4) : HasBook d 13 4 := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => omega
  | 8 => omega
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
  | 42 => exact p42.offer
  | 43 => exact p43.offer
  | 44 => exact p44.offer
  | _ + 45 => omega

end R13H4

end Koala7000.Anchor25QCert.RegularHigh7040

end BundlePiece1

section BundlePiece2

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularHigh7040

namespace R13H5

namespace p8
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 225377⟩
  | 2 => ⟨239, 75, 34, 3200000, 225421⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 188, 2, 1017555, 2184931, 63071404650, 62827225830, 0⟩, ⟨1, 195, 2, 2184932, 4266326, 0, 0, 0⟩, ⟨2, 216, 2, 4266327, 6093272, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_29, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_29)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_29, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_29)
  | 2 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_29, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_29)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_29, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_29)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_29.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_29.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_29.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (205020, 26770325, 8250325, 4203257225)
  | 1 => (205020, 26770325, 8250325, 4203257225)
  | 2 => (205020, 26770325, 8250325, 4203257225)
  | _ => (205020, 26770325, 8250325, 4203257225)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 8) (b.w - 13) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_231_62_29.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_231_62_29.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_231_62_29.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 8 13 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 8 13 5 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p8

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 66955⟩
  | 2 => ⟨239, 75, 34, 3200000, 225673⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 193, 2, 1148626, 3029040, 45121895505, 44879943546, 0⟩, ⟨1, 212, 2, 3029041, 5884740, 0, 0, 0⟩, ⟨2, 221, 2, 5884741, 6093272, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_29, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_29)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_29, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_29)
  | 2 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_29, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_29)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_29, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_29)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_29.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_29.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_29.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (204000, 26534705, 8208410, 4148829005)
  | 1 => (204000, 26534705, 8208410, 4148829005)
  | 2 => (204000, 26534705, 8208410, 4148829005)
  | _ => (204000, 26534705, 8208410, 4148829005)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 13) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_230_62_29.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_230_62_29.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_230_62_29.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 9 13 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 9 13 5 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 225461⟩
  | 2 => ⟨239, 75, 34, 3200000, 225660⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 197, 2, 1279697, 3111185, 41672754896, 41431230846, 0⟩, ⟨1, 201, 2, 3111186, 5917529, 0, 0, 0⟩, ⟨2, 222, 2, 5917530, 6093272, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_29, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_29)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_29, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_29)
  | 2 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_29, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_29)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_29, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_29)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_29.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_29.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_29.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (202980, 26300105, 8166495, 4094871005)
  | 1 => (202980, 26300105, 8166495, 4094871005)
  | 2 => (202980, 26300105, 8166495, 4094871005)
  | _ => (202980, 26300105, 8166495, 4094871005)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 13) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_229_62_29.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_229_62_29.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_229_62_29.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 10 13 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 13 5 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 44745⟩
  | 2 => ⟨239, 75, 34, 3200000, 225675⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 198, 2, 1410768, 3037115, 33695404650, 33454870290, 0⟩, ⟨1, 211, 2, 3037116, 5629006, 0, 0, 0⟩, ⟨2, 218, 2, 5629007, 6093272, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_29, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_29)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_29, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_29)
  | 2 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_29, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_29)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_29, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_29)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_29.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_29.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_29.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (201960, 26066525, 8124580, 4041381185)
  | 1 => (201960, 26066525, 8124580, 4041381185)
  | 2 => (201960, 26066525, 8124580, 4041381185)
  | _ => (201960, 26066525, 8124580, 4041381185)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 13) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_228_62_29.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_228_62_29.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_228_62_29.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 11 13 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 13 5 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 225336⟩
  | 2 => ⟨239, 75, 34, 3200000, 225732⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 202, 2, 1541839, 2796083, 23903404650, 23664085110, 0⟩, ⟨1, 204, 2, 2796084, 4818065, 0, 0, 0⟩, ⟨2, 206, 2, 4818066, 6093272, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_29, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_29)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_29, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_29)
  | 2 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_29, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_29)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_29, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_29)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_29.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_29.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_29.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (200940, 25833965, 8082665, 3988357505)
  | 1 => (200940, 25833965, 8082665, 3988357505)
  | 2 => (200940, 25833965, 8082665, 3988357505)
  | _ => (200940, 25833965, 8082665, 3988357505)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 13) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_227_62_29.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_227_62_29.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_227_62_29.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 12 13 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 13 5 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 150443⟩
  | 2 => ⟨239, 75, 34, 3200000, 44808⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 201, 2, 1672910, 2434071, 14111404650, 13873299930, 0⟩, ⟨1, 191, 2, 2434072, 4784546, 0, 0, 0⟩, ⟨2, 214, 2, 4784547, 6093272, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_29, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_29)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_29, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_29)
  | 2 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_29, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_29)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_29, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_29)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_29.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_29.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_29.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (199920, 25602425, 8040750, 3935797925)
  | 1 => (199920, 25602425, 8040750, 3935797925)
  | 2 => (199920, 25602425, 8040750, 3935797925)
  | _ => (199920, 25602425, 8040750, 3935797925)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 13) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_226_62_29.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_226_62_29.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_226_62_29.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 13 13 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 13 5 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 66944⟩
  | 2 => ⟨239, 75, 34, 3200000, 225713⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 204, 2, 1803981, 2312263, 4319404650, 4082514750, 0⟩, ⟨1, 206, 2, 2312264, 4371558, 0, 0, 0⟩, ⟨2, 202, 2, 4371559, 6093272, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_29, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_29)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_29, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_29)
  | 2 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_29, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_29)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_29, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_29)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_29.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_29.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_29.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (198900, 25371905, 7998835, 3883700405)
  | 1 => (198900, 25371905, 7998835, 3883700405)
  | 2 => (198900, 25371905, 7998835, 3883700405)
  | _ => (198900, 25371905, 7998835, 3883700405)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 13) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_225_62_29.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_225_62_29.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_225_62_29.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 14 13 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 13 5 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨377, 112, 54, 4100000, 223454⟩
  | 1 => ⟨239, 75, 34, 3200000, 2353⟩
  | _ => ⟨377, 112, 54, 4100000, 223454⟩
private def bonds : List AQInterval := [⟨0, 309, 3, 1935052, 5364804, 257670539285, 256787785171, 0⟩, ⟨1, 207, 1, 5364805, 6093272, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_112_54, tailRank_112_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_112_54, tailRank_112_54)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_112_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1044890, 225339290, 76041240, 57906843280)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1044890, 225339290, 76041240, 57906843280)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_377_112_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_99_49, tailRank_99_49)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_29, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_29)
  | _ => (baseRank_99_49, tailRank_99_49)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 5)
  | 0, _ => rank_eq_99_49.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (799425, 163939925, 51545275, 40336389175)
  | 1 => (197880, 25142405, 7956920, 3832062905)
  | _ => (799425, 163939925, 51545275, 40336389175)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 13) (b.u - 5)
  | 0, _ => groupStats_362_99_49.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_224_62_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 15 13 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 13 5 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨377, 112, 54, 4100000, 223477⟩
  | 1 => ⟨239, 75, 34, 3200000, 2353⟩
  | _ => ⟨377, 112, 54, 4100000, 223477⟩
private def bonds : List AQInterval := [⟨0, 310, 3, 2066123, 5474831, 211459458586, 210588841556, 0⟩, ⟨1, 208, 1, 5474832, 6093272, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_112_54, tailRank_112_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_112_54, tailRank_112_54)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_112_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1044890, 225339290, 76041240, 57906843280)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1044890, 225339290, 76041240, 57906843280)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_377_112_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_99_49, tailRank_99_49)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_29, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_29)
  | _ => (baseRank_99_49, tailRank_99_49)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 5)
  | 0, _ => rank_eq_99_49.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (796875, 163016825, 51377400, 40002226975)
  | 1 => (196860, 24913925, 7915005, 3780883385)
  | _ => (796875, 163016825, 51377400, 40002226975)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 13) (b.u - 5)
  | 0, _ => groupStats_361_99_49.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_223_62_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 16 13 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 16 13 5 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨377, 112, 54, 4100000, 223461⟩
  | 1 => ⟨239, 75, 34, 3200000, 2353⟩
  | _ => ⟨377, 112, 54, 4100000, 223461⟩
private def bonds : List AQInterval := [⟨0, 313, 3, 2197194, 5549548, 169639458586, 168772890956, 0⟩, ⟨1, 208, 1, 5549549, 6093272, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_112_54, tailRank_112_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_112_54, tailRank_112_54)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_112_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1044890, 225339290, 76041240, 57906843280)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1044890, 225339290, 76041240, 57906843280)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_377_112_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_99_49, tailRank_99_49)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_29, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_29)
  | _ => (baseRank_99_49, tailRank_99_49)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 5)
  | 0, _ => rank_eq_99_49.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (794325, 162096275, 51209525, 39669908425)
  | 1 => (195840, 24686465, 7873090, 3730159805)
  | _ => (794325, 162096275, 51209525, 39669908425)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 13) (b.u - 5)
  | 0, _ => groupStats_360_99_49.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_222_62_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 17 13 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 13 5 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨377, 112, 54, 4100000, 223465⟩
  | 1 => ⟨239, 75, 34, 3200000, 2353⟩
  | _ => ⟨377, 112, 54, 4100000, 223465⟩
private def bonds : List AQInterval := [⟨0, 315, 3, 2328265, 5577158, 125666968255, 124808497043, 0⟩, ⟨1, 209, 1, 5577159, 6093272, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_112_54, tailRank_112_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_112_54, tailRank_112_54)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_112_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1044890, 225339290, 76041240, 57906843280)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1044890, 225339290, 76041240, 57906843280)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_377_112_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_99_49, tailRank_99_49)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_29, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_29)
  | _ => (baseRank_99_49, tailRank_99_49)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 5)
  | 0, _ => rank_eq_99_49.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (791775, 161178275, 51041650, 39339428425)
  | 1 => (194820, 24460025, 7831175, 3679890125)
  | _ => (791775, 161178275, 51041650, 39339428425)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 13) (b.u - 5)
  | 0, _ => groupStats_359_99_49.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_221_62_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 18 13 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 18 13 5 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨377, 112, 54, 4100000, 223469⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨377, 112, 54, 4100000, 223469⟩
private def bonds : List AQInterval := [⟨0, 317, 3, 2459336, 4507214, 91139865330, 89886576030, 0⟩, ⟨1, 184, 1, 4507215, 6093272, 97583821395, 97500808695, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_112_54, tailRank_112_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_112_54, tailRank_112_54)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_112_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1044890, 225339290, 76041240, 57906843280)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1044890, 225339290, 76041240, 57906843280)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_377_112_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_99_49, tailRank_99_49)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_29, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_29)
  | _ => (baseRank_99_49, tailRank_99_49)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 5)
  | 0, _ => rank_eq_99_49.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (789225, 160262825, 50873775, 39010781875)
  | 1 => (193800, 24234605, 7789260, 3630072305)
  | _ => (789225, 160262825, 50873775, 39010781875)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 13) (b.u - 5)
  | 0, _ => groupStats_358_99_49.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_220_62_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 19 13 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 19 13 5 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 9186⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨360, 122, 59, 4100000, 9186⟩
private def bonds : List AQInterval := [⟨0, 312, 3, 2590407, 4775954, 287096009296, 286119100280, 0⟩, ⟨1, 185, 1, 4775955, 6093272, 91055821395, 90973618575, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_29, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_29)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (882420, 173266940, 62394640, 40283292280)
  | 1 => (192780, 24010205, 7747345, 3580704305)
  | _ => (882420, 173266940, 62394640, 40283292280)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 13) (b.u - 5)
  | 0, _ => groupStats_340_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_219_62_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 20 13 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 13 5 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 44551⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨360, 122, 59, 4100000, 44551⟩
private def bonds : List AQInterval := [⟨0, 315, 3, 2721478, 4986015, 236584009296, 235611991320, 0⟩, ⟨1, 186, 1, 4986016, 6093272, 84527821395, 84446428455, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_29, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_29)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (879340, 172219740, 62171340, 39927244280)
  | 1 => (191760, 23786825, 7705430, 3531784085)
  | _ => (879340, 172219740, 62171340, 39927244280)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 13) (b.u - 5)
  | 0, _ => groupStats_339_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_218_62_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 21 13 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 13 5 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 20078⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨360, 122, 59, 4100000, 20078⟩
private def bonds : List AQInterval := [⟨0, 311, 3, 2852549, 5162721, 201060544000, 199669043120, 0⟩, ⟨1, 187, 1, 5162722, 6093272, 77999821395, 77919238335, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_29, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_29)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (876260, 171175620, 61948040, 39573287600)
  | 1 => (190740, 23564465, 7663515, 3483309605)
  | _ => (876260, 171175620, 61948040, 39573287600)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 13) (b.u - 5)
  | 0, _ => groupStats_338_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_217_62_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 22 13 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 13 5 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 44575⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨360, 122, 59, 4100000, 44575⟩
private def bonds : List AQInterval := [⟨0, 313, 3, 2983620, 5316730, 150548544000, 149161934160, 0⟩, ⟨1, 188, 1, 5316731, 6093272, 71471821395, 71392048215, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_29, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_29)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (873180, 170134580, 61724740, 39221416080)
  | 1 => (189720, 23343125, 7621600, 3435278825)
  | _ => (873180, 170134580, 61724740, 39221416080)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 13) (b.u - 5)
  | 0, _ => groupStats_337_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_216_62_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 23 13 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 13 5 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 66624⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨360, 122, 59, 4100000, 66624⟩
private def bonds : List AQInterval := [⟨0, 315, 3, 3114691, 5454211, 100036544000, 98654825200, 0⟩, ⟨1, 189, 1, 5454212, 6093272, 64943821395, 64864858095, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_29, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_29)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (870100, 169096620, 61501440, 38871623560)
  | 1 => (188700, 23122805, 7579685, 3387689705)
  | _ => (870100, 169096620, 61501440, 38871623560)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 13) (b.u - 5)
  | 0, _ => groupStats_336_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_215_62_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 24 13 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 13 5 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 4377⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 4377⟩
private def bonds : List AQInterval := [⟨0, 333, 3, 3245762, 5168951, 260750058398, 259636995056, 0⟩, ⟨1, 201, 1, 5168952, 6093272, 103708600869, 103616679489, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1373022, 306366690, 114703302, 80603311488)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1373022, 306366690, 114703302, 80603311488)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_116_57, tailRank_116_57)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_29, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_29)
  | _ => (baseRank_116_57, tailRank_116_57)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 5)
  | 0, _ => rank_eq_116_57.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1050960, 218115670, 79071342, 53559063250)
  | 1 => (187680, 22903505, 7537770, 3340540205)
  | _ => (1050960, 218115670, 79071342, 53559063250)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 13) (b.u - 5)
  | 0, _ => groupStats_359_116_57.symm
  | 1, _ => groupStats_214_62_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 25 13 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 13 5 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p25

namespace p26
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 44542⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 44542⟩
private def bonds : List AQInterval := [⟨0, 336, 3, 3376833, 5449144, 274030420818, 272901182902, 0⟩, ⟨1, 202, 1, 5449145, 6093272, 88780602324, 88691110584, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1373022, 306366690, 114703302, 80603311488)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1373022, 306366690, 114703302, 80603311488)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_116_57, tailRank_116_57)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_29, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_29)
  | _ => (baseRank_116_57, tailRank_116_57)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 5)
  | 0, _ => rank_eq_116_57.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1047480, 216866350, 78802831, 53110557370)
  | 1 => (186660, 22685225, 7495855, 3293828285)
  | _ => (1047480, 216866350, 78802831, 53110557370)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 26) (b.w - 13) (b.u - 5)
  | 0, _ => groupStats_358_116_57.symm
  | 1, _ => groupStats_213_62_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 26 13 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 26 13 5 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p26

namespace p27
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 20086⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 20086⟩
private def bonds : List AQInterval := [⟨0, 335, 3, 3507904, 5656722, 196641270974, 195539260112, 0⟩, ⟨1, 209, 1, 5656723, 6093272, 93663793650, 93570252510, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1373022, 306366690, 114703302, 80603311488)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1373022, 306366690, 114703302, 80603311488)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_116_57, tailRank_116_57)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_29, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_29)
  | _ => (baseRank_116_57, tailRank_116_57)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 5)
  | 0, _ => rank_eq_116_57.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1044000, 215620510, 78534320, 52664546650)
  | 1 => (185640, 22467965, 7453940, 3247551905)
  | _ => (1044000, 215620510, 78534320, 52664546650)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 27) (b.w - 13) (b.u - 5)
  | 0, _ => groupStats_357_116_57.symm
  | 1, _ => groupStats_212_62_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 27 13 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 27 13 5 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p27

namespace p28
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 44555⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 44555⟩
private def bonds : List AQInterval := [⟨0, 337, 3, 3638975, 5832920, 133439683573, 132348648570, 0⟩, ⟨1, 210, 1, 5832921, 6093272, 87135793650, 87043062390, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1373022, 306366690, 114703302, 80603311488)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1373022, 306366690, 114703302, 80603311488)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_116_57, tailRank_116_57)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_29, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_29)
  | _ => (baseRank_116_57, tailRank_116_57)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 5)
  | 0, _ => rank_eq_116_57.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1040520, 214378150, 78265809, 52221024130)
  | 1 => (184620, 22251725, 7412025, 3201709025)
  | _ => (1040520, 214378150, 78265809, 52221024130)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 28) (b.w - 13) (b.u - 5)
  | 0, _ => groupStats_356_116_57.symm
  | 1, _ => groupStats_211_62_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 28 13 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 28 13 5 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p28

namespace p29
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 44555⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 44555⟩
private def bonds : List AQInterval := [⟨0, 339, 3, 3770046, 5992504, 70238096194, 69158045784, 0⟩, ⟨1, 211, 1, 5992505, 6093272, 80607793650, 80515872270, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1373022, 306366690, 114703302, 80603311488)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1373022, 306366690, 114703302, 80603311488)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_116_57, tailRank_116_57)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_29, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_29)
  | _ => (baseRank_116_57, tailRank_116_57)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 5)
  | 0, _ => rank_eq_116_57.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1037040, 213139270, 77997298, 51779982850)
  | 1 => (183600, 22036505, 7370110, 3156297605)
  | _ => (1037040, 213139270, 77997298, 51779982850)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 29) (b.w - 13) (b.u - 5)
  | 0, _ => groupStats_355_116_57.symm
  | 1, _ => groupStats_210_62_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 29 13 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 29 13 5 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p29

namespace p30
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 66578⟩
  | _ => ⟨384, 129, 62, 4200000, 66578⟩
private def bonds : List AQInterval := [⟨0, 341, 3, 3901117, 6093272, 63726680934, 62085387654, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1373022, 306366690, 114703302, 80603311488)
  | _ => (1373022, 306366690, 114703302, 80603311488)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_116_57, tailRank_116_57)
  | _ => (baseRank_116_57, tailRank_116_57)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 5)
  | 0, _ => rank_eq_116_57.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1033560, 211903870, 77728787, 51341415850)
  | _ => (1033560, 211903870, 77728787, 51341415850)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 30) (b.w - 13) (b.u - 5)
  | 0, _ => groupStats_354_116_57.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 30 13 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 30 13 5 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p30

namespace p31
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 66580⟩
  | _ => ⟨384, 129, 62, 4200000, 66580⟩
private def bonds : List AQInterval := [⟨0, 343, 3, 4032188, 6093272, 5262680934, 3626913894, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1373022, 306366690, 114703302, 80603311488)
  | _ => (1373022, 306366690, 114703302, 80603311488)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_116_57, tailRank_116_57)
  | _ => (baseRank_116_57, tailRank_116_57)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 5)
  | 0, _ => rank_eq_116_57.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1030080, 210671950, 77460276, 50905316170)
  | _ => (1030080, 210671950, 77460276, 50905316170)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 31) (b.w - 13) (b.u - 5)
  | 0, _ => groupStats_353_116_57.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 31 13 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 31 13 5 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨334, 99, 47, 4100000, 9159⟩
  | _ => ⟨334, 99, 47, 4100000, 9159⟩
private def bonds : List AQInterval := [⟨0, 287, 2, 4163259, 6093272, 156988028221, 156587030828, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_99_47, Koala7000.Anchor25QCert.HighRoute7040.tailRank_99_47)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_99_47, Koala7000.Anchor25QCert.HighRoute7040.tailRank_99_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_99_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (726312, 138728560, 46677192, 31585420808)
  | _ => (726312, 138728560, 46677192, 31585420808)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_334_99_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_86_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_86_42)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_86_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_86_42)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_86_42.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (503100, 86472570, 28130600, 17777922150)
  | _ => (503100, 86472570, 28130600, 17777922150)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 32) (b.w - 13) (b.u - 5)
  | 0, _ => groupStats_302_86_42.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 32 13 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 32 13 5 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p32

namespace p33
private def book : Nat → BankSpec
  | 0 => ⟨334, 99, 47, 4100000, 1500⟩
  | _ => ⟨334, 99, 47, 4100000, 1500⟩
private def bonds : List AQInterval := [⟨0, 290, 2, 4294330, 6093272, 103236210367, 102649522212, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_99_47, Koala7000.Anchor25QCert.HighRoute7040.tailRank_99_47)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_99_47, Koala7000.Anchor25QCert.HighRoute7040.tailRank_99_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_99_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (726312, 138728560, 46677192, 31585420808)
  | _ => (726312, 138728560, 46677192, 31585420808)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_334_99_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_86_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_86_42)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_86_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_86_42)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_86_42.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (501165, 85888200, 28020004, 17601442410)
  | _ => (501165, 85888200, 28020004, 17601442410)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 33) (b.w - 13) (b.u - 5)
  | 0, _ => groupStats_301_86_42.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 33 13 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 33 13 5 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p33

namespace p34
private def book : Nat → BankSpec
  | 0 => ⟨334, 99, 47, 4100000, 1500⟩
  | _ => ⟨334, 99, 47, 4100000, 1500⟩
private def bonds : List AQInterval := [⟨0, 291, 2, 4425401, 6093272, 97361048835, 96774929567, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_99_47, Koala7000.Anchor25QCert.HighRoute7040.tailRank_99_47)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_99_47, Koala7000.Anchor25QCert.HighRoute7040.tailRank_99_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_99_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (726312, 138728560, 46677192, 31585420808)
  | _ => (726312, 138728560, 46677192, 31585420808)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_334_99_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_86_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_86_42)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_86_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_86_42)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_86_42.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (499230, 85305765, 27909408, 17426129475)
  | _ => (499230, 85305765, 27909408, 17426129475)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 34) (b.w - 13) (b.u - 5)
  | 0, _ => groupStats_300_86_42.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 34 13 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 34 13 5 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p34

namespace p35
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 277, 2, 4556472, 6093272, 63195886284, 62825300679, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_87_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_87_42)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_87_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_87_42)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_87_42.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (449995, 70210099, 25358433, 12969341499)
  | _ => (449995, 70210099, 25358433, 12969341499)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 35) (b.w - 13) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_270_87_42.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 35 13 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 35 13 5 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p35

namespace p36
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 278, 2, 4687543, 6093272, 41839091307, 41473149411, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_87_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_87_42)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_87_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_87_42)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_87_42.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (448017, 69676039, 25244096, 12825145299)
  | _ => (448017, 69676039, 25244096, 12825145299)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 36) (b.w - 13) (b.u - 5)
  | 0, _ => groupStats_269_87_42.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 36 13 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 36 13 5 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p36

namespace p37
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 279, 2, 4818614, 6093272, 35126498224, 34595279890, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_87_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_87_42)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_87_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_87_42)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_87_42.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (446039, 69143957, 25129759, 12682015241)
  | _ => (446039, 69143957, 25129759, 12682015241)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 37) (b.w - 13) (b.u - 5)
  | 0, _ => groupStats_268_87_42.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 37 13 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 37 13 5 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p37

namespace p38
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 281, 2, 4949685, 6093272, 16251472896, 15722596245, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_87_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_87_42)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_87_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_87_42)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_87_42.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (444061, 68613853, 25015422, 12539947369)
  | _ => (444061, 68613853, 25015422, 12539947369)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 38) (b.w - 13) (b.u - 5)
  | 0, _ => groupStats_267_87_42.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 38 13 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 38 13 5 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p38

namespace p39
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 283, 2, 5080756, 6093272, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_87_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_87_42)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_87_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_87_42)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_87_42.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (442083, 68085727, 24901085, 12398937727)
  | _ => (442083, 68085727, 24901085, 12398937727)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 39) (b.w - 13) (b.u - 5)
  | 0, _ => groupStats_266_87_42.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 39 13 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 39 13 5 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p39

namespace p40
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 286, 2, 5211827, 6093272, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_87_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_87_42)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_87_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_87_42)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_87_42.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (440105, 67559579, 24786748, 12258982359)
  | _ => (440105, 67559579, 24786748, 12258982359)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 40) (b.w - 13) (b.u - 5)
  | 0, _ => groupStats_265_87_42.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 40 13 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 40 13 5 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p40

namespace p41
private def book : Nat → BankSpec
  | 0 => ⟨346, 104, 50, 4100000, 2050⟩
  | 1 => ⟨239, 75, 34, 3200000, 881⟩
  | _ => ⟨346, 104, 50, 4100000, 2050⟩
private def bonds : List AQInterval := [⟨0, 309, 2, 5342898, 6025183, 101338586508, 100886717535, 0⟩, ⟨1, 203, 1, 6025184, 6093272, 65481405243, 65395962903, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_104_50, Koala7000.Anchor25QCert.HighRoute7040.tailRank_104_50)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_104_50, Koala7000.Anchor25QCert.HighRoute7040.tailRank_104_50)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_104_50.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (827475, 164010220, 55881465, 38701983760)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (827475, 164010220, 55881465, 38701983760)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_346_104_50.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_91_45, Koala7000.Anchor25QCert.RegularTail7040.tailRank_91_45)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_29, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_29)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_91_45, Koala7000.Anchor25QCert.RegularTail7040.tailRank_91_45)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_91_45.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (563201, 98311545, 33294800, 20447163645)
  | 1 => (171360, 19533425, 6867130, 2644271885)
  | _ => (563201, 98311545, 33294800, 20447163645)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 41) (b.w - 13) (b.u - 5)
  | 0, _ => groupStats_305_91_45.symm
  | 1, _ => groupStats_198_62_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 41 13 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 41 13 5 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p41

namespace p42
private def book : Nat → BankSpec
  | 0 => ⟨346, 104, 50, 4100000, 2050⟩
  | 1 => ⟨210, 71, 31, 3200000, 881⟩
  | _ => ⟨346, 104, 50, 4100000, 2050⟩
private def bonds : List AQInterval := [⟨0, 304, 2, 5473969, 5878356, 49572025686, 49140722901, 0⟩, ⟨1, 179, 1, 5878357, 6093272, 19503853751, 19443373183, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_104_50, Koala7000.Anchor25QCert.HighRoute7040.tailRank_104_50)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_31)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_104_50, Koala7000.Anchor25QCert.HighRoute7040.tailRank_104_50)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_104_50.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_31.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (827475, 164010220, 55881465, 38701983760)
  | 1 => (230256, 28116160, 10490000, 4050029200)
  | _ => (827475, 164010220, 55881465, 38701983760)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_346_104_50.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_210_71_31.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_91_45, Koala7000.Anchor25QCert.RegularTail7040.tailRank_91_45)
  | 1 => (baseRank_58_26, tailRank_58_26)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_91_45, Koala7000.Anchor25QCert.RegularTail7040.tailRank_91_45)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_91_45.symm
  | 1, _ => rank_eq_58_26.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (561039, 97652135, 33163999, 20246043595)
  | 1 => (124740, 12219471, 4645602, 1410147387)
  | _ => (561039, 97652135, 33163999, 20246043595)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 42) (b.w - 13) (b.u - 5)
  | 0, _ => groupStats_304_91_45.symm
  | 1, _ => groupStats_168_58_26.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 42 13 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 42 13 5 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p42

namespace p43
private def book : Nat → BankSpec
  | 0 => ⟨346, 104, 50, 4100000, 2050⟩
  | 1 => ⟨191, 66, 30, 3200000, 2257⟩
  | _ => ⟨346, 104, 50, 4100000, 2050⟩
private def bonds : List AQInterval := [⟨0, 306, 2, 5605040, 5837392, 22979425686, 22550697843, 0⟩, ⟨1, 170, 1, 5837393, 6093272, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_104_50, Koala7000.Anchor25QCert.HighRoute7040.tailRank_104_50)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_66_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_66_30)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_104_50, Koala7000.Anchor25QCert.HighRoute7040.tailRank_104_50)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_104_50.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_66_30.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (827475, 164010220, 55881465, 38701983760)
  | 1 => (182373, 20314517, 7742746, 2664654197)
  | _ => (827475, 164010220, 55881465, 38701983760)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_346_104_50.symm
  | 1, _ => Koala7000.Anchor25QCert.TailLow7040.groupStats_191_66_30.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_91_45, Koala7000.Anchor25QCert.RegularTail7040.tailRank_91_45)
  | 1 => (baseRank_53_25, tailRank_53_25)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_91_45, Koala7000.Anchor25QCert.RegularTail7040.tailRank_91_45)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_91_45.symm
  | 1, _ => rank_eq_53_25.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (558877, 96994887, 33033198, 20046240203)
  | 1 => (92365, 8011250, 3148730, 816155990)
  | _ => (558877, 96994887, 33033198, 20046240203)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 43) (b.w - 13) (b.u - 5)
  | 0, _ => groupStats_303_91_45.symm
  | 1, _ => groupStats_148_53_25.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 43 13 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 43 13 5 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p43

namespace p44
private def book : Nat → BankSpec
  | 0 => ⟨191, 66, 30, 3200000, 2257⟩
  | _ => ⟨191, 66, 30, 3200000, 2257⟩
private def bonds : List AQInterval := [⟨0, 172, 1, 5736111, 6093272, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_66_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_66_30)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_66_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_66_30)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_66_30.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (182373, 20314517, 7742746, 2664654197)
  | _ => (182373, 20314517, 7742746, 2664654197)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.TailLow7040.groupStats_191_66_30.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_53_25, tailRank_53_25)
  | _ => (baseRank_53_25, tailRank_53_25)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 5)
  | 0, _ => rank_eq_53_25.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (91611, 7899658, 3122249, 799640374)
  | _ => (91611, 7899658, 3122249, 799640374)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 44) (b.w - 13) (b.u - 5)
  | 0, _ => groupStats_147_53_25.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 44 13 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 44 13 5 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p44

theorem choose (d : Nat) (hd : 13 - 5 ≤ d) (hdHi : d ≤ 44)
    (hLive : lamStartExact d 13 2901 3100 ≤ 6093272) (hReg : Regular d 13 5) : HasBook d 13 5 := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => omega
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
  | 42 => exact p42.offer
  | 43 => exact p43.offer
  | 44 => exact p44.offer
  | _ + 45 => omega

end R13H5

end Koala7000.Anchor25QCert.RegularHigh7040

end BundlePiece2

section BundlePiece3

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularHigh7040

namespace R13H6

namespace p7
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 225354⟩
  | 2 => ⟨239, 75, 34, 3200000, 225464⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 188, 2, 886484, 2167008, 63167404650, 62923213920, 0⟩, ⟨1, 196, 2, 2167009, 4468844, 0, 0, 0⟩, ⟨2, 216, 2, 4468845, 6093272, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_28, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_28)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_28, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_28)
  | 2 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_28, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_28)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_28, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_28)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_28.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_28.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_28.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (205030, 26874155, 8231650, 4237258585)
  | 1 => (205030, 26874155, 8231650, 4237258585)
  | 2 => (205030, 26874155, 8231650, 4237258585)
  | _ => (205030, 26874155, 8231650, 4237258585)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 7) (b.w - 13) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_232_62_28.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_232_62_28.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_232_62_28.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 7 13 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 7 13 6 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p7

namespace p8
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 199, 2, 1017555, 2909711, 53423404650, 53180422785, 0⟩, ⟨0, 180, 1, 2909712, 6093272, 161727814045, 161633925530, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_28, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_28)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_28, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_28)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_28.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (204015, 26638675, 8190035, 4182627225)
  | _ => (204015, 26638675, 8190035, 4182627225)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 8) (b.w - 13) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_231_62_28.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 8 13 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 8 13 6 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p8

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 225463⟩
  | 2 => ⟨239, 75, 34, 3200000, 225672⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 194, 2, 1148626, 3028586, 37946617961, 37705556184, 0⟩, ⟨1, 200, 2, 3028587, 5883306, 0, 0, 0⟩, ⟨2, 221, 2, 5883307, 6093272, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_28, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_28)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_28, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_28)
  | 2 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_28, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_28)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_28, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_28)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_28.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_28.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_28.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (203000, 26404210, 8148420, 4128465810)
  | 1 => (203000, 26404210, 8148420, 4128465810)
  | 2 => (203000, 26404210, 8148420, 4128465810)
  | _ => (203000, 26404210, 8148420, 4128465810)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 13) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_230_62_28.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_230_62_28.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_230_62_28.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 9 13 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 9 13 6 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 225469⟩
  | 2 => ⟨239, 75, 34, 3200000, 225676⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 198, 2, 1279697, 3056669, 33729009915, 33488471386, 0⟩, ⟨1, 200, 2, 3056670, 5809776, 0, 0, 0⟩, ⟨2, 220, 2, 5809777, 6093272, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_28, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_28)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_28, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_28)
  | 2 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_28, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_28)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_28, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_28)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_28.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_28.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_28.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (201985, 26170760, 8106805, 4074772310)
  | 1 => (201985, 26170760, 8106805, 4074772310)
  | 2 => (201985, 26170760, 8106805, 4074772310)
  | _ => (201985, 26170760, 8106805, 4074772310)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 13) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_229_62_28.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_229_62_28.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_229_62_28.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 10 13 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 13 6 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 150301⟩
  | 2 => ⟨239, 75, 34, 3200000, 225826⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 204, 2, 1410768, 2876935, 24191404650, 23952049380, 0⟩, ⟨1, 207, 2, 2876936, 5257530, 0, 0, 0⟩, ⟨2, 206, 2, 5257531, 6093272, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_28, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_28)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_28, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_28)
  | 2 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_28, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_28)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_28, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_28)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_28.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_28.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_28.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (200970, 25938325, 8065190, 4021544695)
  | 1 => (200970, 25938325, 8065190, 4021544695)
  | 2 => (200970, 25938325, 8065190, 4021544695)
  | _ => (200970, 25938325, 8065190, 4021544695)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 13) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_228_62_28.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_228_62_28.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_228_62_28.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 11 13 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 13 6 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 225493⟩
  | 2 => ⟨239, 75, 34, 3200000, 100464⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 200, 2, 1541839, 2541384, 14447404650, 14209258245, 0⟩, ⟨1, 193, 2, 2541385, 5079731, 0, 0, 0⟩, ⟨2, 213, 2, 5079732, 6093272, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_28, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_28)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_28, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_28)
  | 2 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_28, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_28)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_28, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_28)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_28.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_28.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_28.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (199955, 25706905, 8023575, 3968780935)
  | 1 => (199955, 25706905, 8023575, 3968780935)
  | 2 => (199955, 25706905, 8023575, 3968780935)
  | _ => (199955, 25706905, 8023575, 3968780935)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 13) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_227_62_28.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_227_62_28.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_227_62_28.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 12 13 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 13 6 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 13473⟩
  | 2 => ⟨239, 75, 34, 3200000, 225742⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 202, 2, 1672910, 2310664, 4703404650, 4466467110, 0⟩, ⟨1, 207, 2, 2310665, 4504397, 0, 0, 0⟩, ⟨2, 202, 2, 4504398, 6093272, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_28, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_28)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_28, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_28)
  | 2 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_28, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_28)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_28, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_28)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_28.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_28.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_28.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (198940, 25476500, 7981960, 3916479000)
  | 1 => (198940, 25476500, 7981960, 3916479000)
  | 2 => (198940, 25476500, 7981960, 3916479000)
  | _ => (198940, 25476500, 7981960, 3916479000)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 13) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_226_62_28.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_226_62_28.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_226_62_28.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 13 13 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 13 6 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 13475⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 204, 2, 1803981, 2239876, 0, 0, 0⟩, ⟨1, 204, 2, 2239877, 4040427, 0, 0, 0⟩, ⟨2, 194, 1, 4040428, 6093272, 137212602324, 137117101989, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_28, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_28)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_28, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_28)
  | 2 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_28, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_28)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_28, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_28)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_28.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_28.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_28.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (197925, 25247110, 7940345, 3864636860)
  | 1 => (197925, 25247110, 7940345, 3864636860)
  | 2 => (197925, 25247110, 7940345, 3864636860)
  | _ => (197925, 25247110, 7940345, 3864636860)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 13) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_225_62_28.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_225_62_28.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_225_62_28.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 14 13 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 13 6 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨377, 112, 54, 4100000, 223454⟩
  | 1 => ⟨239, 75, 34, 3200000, 2353⟩
  | _ => ⟨377, 112, 54, 4100000, 223454⟩
private def bonds : List AQInterval := [⟨0, 309, 3, 1935052, 5374579, 248137065330, 246868574106, 0⟩, ⟨1, 208, 1, 5374580, 6093272, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_112_54, tailRank_112_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_112_54, tailRank_112_54)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_112_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1044890, 225339290, 76041240, 57906843280)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1044890, 225339290, 76041240, 57906843280)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_377_112_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_99_48, tailRank_99_48)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_28, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_28)
  | _ => (baseRank_99_48, tailRank_99_48)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 6)
  | 0, _ => rank_eq_99_48.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (798798, 163810920, 51483516, 40304711174)
  | 1 => (196910, 25018735, 7898730, 3813252485)
  | _ => (798798, 163810920, 51483516, 40304711174)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 13) (b.u - 6)
  | 0, _ => groupStats_362_99_48.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_224_62_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 15 13 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 13 6 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨377, 112, 54, 4100000, 223438⟩
  | 1 => ⟨239, 75, 34, 3200000, 2353⟩
  | _ => ⟨377, 112, 54, 4100000, 223438⟩
private def bonds : List AQInterval := [⟨0, 312, 3, 2066123, 5448890, 206349865330, 205085420330, 0⟩, ⟨1, 208, 1, 5448891, 6093272, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_112_54, tailRank_112_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_112_54, tailRank_112_54)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_112_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1044890, 225339290, 76041240, 57906843280)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1044890, 225339290, 76041240, 57906843280)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_377_112_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_99_48, tailRank_99_48)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_28, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_28)
  | _ => (baseRank_99_48, tailRank_99_48)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 6)
  | 0, _ => rank_eq_99_48.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (796250, 162888544, 51315838, 39970811062)
  | 1 => (195895, 24791375, 7857115, 3762323845)
  | _ => (796250, 162888544, 51315838, 39970811062)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 13) (b.u - 6)
  | 0, _ => groupStats_361_99_48.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_223_62_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 16 13 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 16 13 6 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨377, 112, 54, 4100000, 223442⟩
  | 1 => ⟨239, 75, 34, 3200000, 2353⟩
  | _ => ⟨377, 112, 54, 4100000, 223442⟩
private def bonds : List AQInterval := [⟨0, 314, 3, 2197194, 5483766, 164562665330, 163302266554, 0⟩, ⟨1, 208, 1, 5483767, 6093272, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_112_54, tailRank_112_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_112_54, tailRank_112_54)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_112_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1044890, 225339290, 76041240, 57906843280)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1044890, 225339290, 76041240, 57906843280)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_377_112_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_99_48, tailRank_99_48)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_28, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_28)
  | _ => (baseRank_99_48, tailRank_99_48)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 6)
  | 0, _ => rank_eq_99_48.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (793702, 161968716, 51148160, 39638753154)
  | 1 => (194880, 24565030, 7815500, 3711848910)
  | _ => (793702, 161968716, 51148160, 39638753154)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 13) (b.u - 6)
  | 0, _ => groupStats_360_99_48.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_222_62_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 17 13 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 13 6 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨377, 112, 54, 4100000, 223446⟩
  | 1 => ⟨239, 75, 34, 3200000, 2353⟩
  | _ => ⟨377, 112, 54, 4100000, 223446⟩
private def bonds : List AQInterval := [⟨0, 316, 3, 2328265, 5430624, 120833058586, 119971216844, 0⟩, ⟨1, 208, 1, 5430625, 6093272, 96463793650, 96369905135, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_112_54, tailRank_112_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_112_54, tailRank_112_54)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_112_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1044890, 225339290, 76041240, 57906843280)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1044890, 225339290, 76041240, 57906843280)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_377_112_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_99_48, tailRank_99_48)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_28, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_28)
  | _ => (baseRank_99_48, tailRank_99_48)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 6)
  | 0, _ => rank_eq_99_48.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (791154, 161051436, 50980482, 39308532354)
  | 1 => (193865, 24339700, 7773885, 3661825650)
  | _ => (791154, 161051436, 50980482, 39308532354)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 13) (b.u - 6)
  | 0, _ => groupStats_359_99_48.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_221_62_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 18 13 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 18 13 6 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨377, 112, 54, 4100000, 223469⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨377, 112, 54, 4100000, 223469⟩
private def bonds : List AQInterval := [⟨0, 317, 3, 2459336, 4507214, 80988265330, 79735959002, 0⟩, ⟨1, 184, 1, 4507215, 6093272, 94303821395, 94221215620, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_112_54, tailRank_112_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_112_54, tailRank_112_54)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_112_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1044890, 225339290, 76041240, 57906843280)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1044890, 225339290, 76041240, 57906843280)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_377_112_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_99_48, tailRank_99_48)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_28, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_28)
  | _ => (baseRank_99_48, tailRank_99_48)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 6)
  | 0, _ => rank_eq_99_48.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (788606, 160136704, 50812804, 38980143566)
  | 1 => (192850, 24115385, 7732270, 3612252035)
  | _ => (788606, 160136704, 50812804, 38980143566)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 13) (b.u - 6)
  | 0, _ => groupStats_358_99_48.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_220_62_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 19 13 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 19 13 6 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 13539⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨360, 122, 59, 4100000, 13539⟩
private def bonds : List AQInterval := [⟨0, 312, 3, 2590407, 4775954, 280536009296, 279559735480, 0⟩, ⟨1, 185, 1, 4775955, 6093272, 87807821395, 87726021530, 0⟩]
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
  | 0 => (baseRank_109_53, tailRank_109_53)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_28, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_28)
  | _ => (baseRank_109_53, tailRank_109_53)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 6)
  | 0, _ => rank_eq_109_53.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (881847, 173153916, 62332470, 40257078894)
  | 1 => (191835, 23892085, 7690655, 3563126035)
  | _ => (881847, 173153916, 62332470, 40257078894)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 13) (b.u - 6)
  | 0, _ => groupStats_340_109_53.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_219_62_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 20 13 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 13 6 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 4351⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨360, 122, 59, 4100000, 4351⟩
private def bonds : List AQInterval := [⟨0, 309, 3, 2721478, 4986015, 207830775885, 206887977903, 0⟩, ⟨1, 186, 1, 4986016, 6093272, 81311821395, 81230827440, 0⟩]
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
  | 0 => (baseRank_109_53, tailRank_109_53)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_28, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_28)
  | _ => (baseRank_109_53, tailRank_109_53)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 6)
  | 0, _ => rank_eq_109_53.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (878769, 172107396, 62109387, 39901262094)
  | 1 => (190820, 23669800, 7649040, 3514445620)
  | _ => (878769, 172107396, 62109387, 39901262094)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 13) (b.u - 6)
  | 0, _ => groupStats_339_109_53.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_218_62_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 21 13 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 13 6 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 29876⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨360, 122, 59, 4100000, 29876⟩
private def bonds : List AQInterval := [⟨0, 311, 3, 2852549, 5162721, 191728944000, 190338346692, 0⟩, ⟨1, 187, 1, 5162722, 6093272, 74815821395, 74735633350, 0⟩]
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
  | 0 => (baseRank_109_53, tailRank_109_53)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_28, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_28)
  | _ => (baseRank_109_53, tailRank_109_53)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 6)
  | 0, _ => rank_eq_109_53.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (875691, 171063954, 61886304, 39547535256)
  | 1 => (189805, 23448530, 7607425, 3466208760)
  | _ => (875691, 171063954, 61886304, 39547535256)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 13) (b.u - 6)
  | 0, _ => groupStats_338_109_53.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_217_62_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 22 13 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 13 6 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 44575⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨360, 122, 59, 4100000, 44575⟩
private def bonds : List AQInterval := [⟨0, 313, 3, 2983620, 5316730, 141249744000, 139864034556, 0⟩, ⟨1, 188, 1, 5316731, 6093272, 68319821395, 68240439260, 0⟩]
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
  | 0 => (baseRank_109_53, tailRank_109_53)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_28, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_28)
  | _ => (baseRank_109_53, tailRank_109_53)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 6)
  | 0, _ => rank_eq_109_53.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (872613, 170023590, 61663221, 39195892224)
  | 1 => (188790, 23228275, 7565810, 3418413425)
  | _ => (872613, 170023590, 61663221, 39195892224)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 13) (b.u - 6)
  | 0, _ => groupStats_337_109_53.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_216_62_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 23 13 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 13 6 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 13555⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 13555⟩
private def bonds : List AQInterval := [⟨0, 334, 3, 3114691, 5003823, 328160008344, 327020701714, 0⟩, ⟨1, 201, 1, 5003824, 6093272, 108422199417, 108329116812, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1373022, 306366690, 114703302, 80603311488)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1373022, 306366690, 114703302, 80603311488)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_116_56, tailRank_116_56)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_28, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_28)
  | _ => (baseRank_116_56, tailRank_116_56)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 6)
  | 0, _ => rank_eq_116_56.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1053531, 219178490, 79235320, 53963410880)
  | 1 => (187775, 23009035, 7524195, 3371057585)
  | _ => (1053531, 219178490, 79235320, 53963410880)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 13) (b.u - 6)
  | 0, _ => groupStats_360_116_56.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_215_62_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 24 13 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 13 6 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 20080⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 20080⟩
private def bonds : List AQInterval := [⟨0, 334, 3, 3245762, 5301119, 255382445846, 254264906726, 0⟩, ⟨1, 202, 1, 5301120, 6093272, 93580600869, 93489935994, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1373022, 306366690, 114703302, 80603311488)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1373022, 306366690, 114703302, 80603311488)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_116_56, tailRank_116_56)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_28, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_28)
  | _ => (baseRank_116_56, tailRank_116_56)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 6)
  | 0, _ => rank_eq_116_56.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1050054, 217926770, 78967154, 53512791680)
  | 1 => (186760, 22790810, 7482580, 3324139210)
  | _ => (1050054, 217926770, 78967154, 53512791680)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 13) (b.u - 6)
  | 0, _ => groupStats_359_116_56.symm
  | 1, _ => groupStats_214_62_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 25 13 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 13 6 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p25

namespace p26
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 20084⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 20084⟩
private def bonds : List AQInterval := [⟨0, 334, 3, 3376833, 5518653, 254370245846, 253252802403, 0⟩, ⟨1, 203, 1, 5518654, 6093272, 87084600869, 86994741904, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1373022, 306366690, 114703302, 80603311488)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1373022, 306366690, 114703302, 80603311488)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_116_56, tailRank_116_56)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_28, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_28)
  | _ => (baseRank_116_56, tailRank_116_56)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 6)
  | 0, _ => rank_eq_116_56.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1046577, 216678527, 78698988, 53064672443)
  | 1 => (185745, 22573600, 7440965, 3277656270)
  | _ => (1046577, 216678527, 78698988, 53064672443)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 26) (b.w - 13) (b.u - 6)
  | 0, _ => groupStats_358_116_56.symm
  | 1, _ => groupStats_213_62_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 26 13 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 26 13 6 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p26

namespace p27
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 44550⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 44550⟩
private def bonds : List AQInterval := [⟨0, 336, 3, 3507904, 5704341, 191273658398, 190167162230, 0⟩, ⟨1, 204, 1, 5704342, 6093272, 80588600869, 80499547814, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1373022, 306366690, 114703302, 80603311488)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1373022, 306366690, 114703302, 80603311488)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_116_56, tailRank_116_56)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_28, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_28)
  | _ => (baseRank_116_56, tailRank_116_56)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 6)
  | 0, _ => rank_eq_116_56.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1043100, 215433761, 78430822, 52619046215)
  | 1 => (184730, 22357405, 7399350, 3231606735)
  | _ => (1043100, 215433761, 78430822, 52619046215)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 27) (b.w - 13) (b.u - 6)
  | 0, _ => groupStats_357_116_56.symm
  | 1, _ => groupStats_212_62_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 27 13 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 27 13 6 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p27

namespace p28
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 66570⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 66570⟩
private def bonds : List AQInterval := [⟨0, 338, 3, 3638975, 5864317, 128172870974, 127077332006, 0⟩, ⟨1, 211, 1, 5864318, 6093272, 85391792220, 85298709615, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1373022, 306366690, 114703302, 80603311488)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1373022, 306366690, 114703302, 80603311488)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_116_56, tailRank_116_56)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_28, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_28)
  | _ => (baseRank_116_56, tailRank_116_56)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 6)
  | 0, _ => rank_eq_116_56.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1039623, 214192472, 78162656, 52175906042)
  | 1 => (183715, 22142225, 7357735, 3185988575)
  | _ => (1039623, 214192472, 78162656, 52175906042)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 28) (b.w - 13) (b.u - 6)
  | 0, _ => groupStats_356_116_56.symm
  | 1, _ => groupStats_211_62_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 28 13 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 28 13 6 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p28

namespace p29
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 66572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 66572⟩
private def bonds : List AQInterval := [⟨0, 340, 3, 3770046, 6009711, 65072083573, 63987510936, 0⟩, ⟨1, 212, 1, 6009712, 6093272, 78895792220, 78803515525, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1373022, 306366690, 114703302, 80603311488)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1373022, 306366690, 114703302, 80603311488)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_116_56, tailRank_116_56)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_28, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_28)
  | _ => (baseRank_116_56, tailRank_116_56)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 6)
  | 0, _ => rank_eq_116_56.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1036146, 212954660, 77894490, 51735244970)
  | 1 => (182700, 21928060, 7316120, 3140799760)
  | _ => (1036146, 212954660, 77894490, 51735244970)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 29) (b.w - 13) (b.u - 6)
  | 0, _ => groupStats_355_116_56.symm
  | 1, _ => groupStats_210_62_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 29 13 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 29 13 6 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p29

namespace p30
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 66578⟩
  | _ => ⟨384, 129, 62, 4200000, 66578⟩
private def bonds : List AQInterval := [⟨0, 341, 3, 3901117, 6093272, 48757880934, 47118002562, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1373022, 306366690, 114703302, 80603311488)
  | _ => (1373022, 306366690, 114703302, 80603311488)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_116_56, tailRank_116_56)
  | _ => (baseRank_116_56, tailRank_116_56)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 6)
  | 0, _ => rank_eq_116_56.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1032669, 211720325, 77626324, 51297056045)
  | _ => (1032669, 211720325, 77626324, 51297056045)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 30) (b.w - 13) (b.u - 6)
  | 0, _ => groupStats_354_116_56.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 30 13 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 30 13 6 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p30

namespace p31
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 44553⟩
  | _ => ⟨384, 129, 62, 4200000, 44553⟩
private def bonds : List AQInterval := [⟨0, 344, 3, 4032188, 6093272, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1373022, 306366690, 114703302, 80603311488)
  | _ => (1373022, 306366690, 114703302, 80603311488)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_116_56, tailRank_116_56)
  | _ => (baseRank_116_56, tailRank_116_56)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 6)
  | 0, _ => rank_eq_116_56.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1029192, 210489467, 77358158, 50861332313)
  | _ => (1029192, 210489467, 77358158, 50861332313)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 31) (b.w - 13) (b.u - 6)
  | 0, _ => groupStats_353_116_56.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 31 13 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 31 13 6 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨334, 99, 47, 4100000, 20067⟩
  | _ => ⟨334, 99, 47, 4100000, 20067⟩
private def bonds : List AQInterval := [⟨0, 288, 2, 4163259, 6093272, 153523523149, 153120847637, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_99_47, Koala7000.Anchor25QCert.HighRoute7040.tailRank_99_47)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_99_47, Koala7000.Anchor25QCert.HighRoute7040.tailRank_99_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_99_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (726312, 138728560, 46677192, 31585420808)
  | _ => (726312, 138728560, 46677192, 31585420808)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_334_99_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_86_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_86_41)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_86_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_86_41)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_86_41.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (502320, 86338021, 28064302, 17750318425)
  | _ => (502320, 86338021, 28064302, 17750318425)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 32) (b.w - 13) (b.u - 6)
  | 0, _ => groupStats_302_86_41.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 32 13 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 32 13 6 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p32

namespace p33
private def book : Nat → BankSpec
  | 0 => ⟨334, 99, 47, 4100000, 1500⟩
  | _ => ⟨334, 99, 47, 4100000, 1500⟩
private def bonds : List AQInterval := [⟨0, 290, 2, 4294330, 6093272, 93842418021, 93256639460, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_99_47, Koala7000.Anchor25QCert.HighRoute7040.tailRank_99_47)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_99_47, Koala7000.Anchor25QCert.HighRoute7040.tailRank_99_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_99_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (726312, 138728560, 46677192, 31585420808)
  | _ => (726312, 138728560, 46677192, 31585420808)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_334_99_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_86_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_86_41)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_86_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_86_41)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_86_41.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (500388, 85754557, 27953961, 17574112297)
  | _ => (500388, 85754557, 27953961, 17574112297)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 33) (b.w - 13) (b.u - 6)
  | 0, _ => groupStats_301_86_41.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 33 13 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 33 13 6 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p33

namespace p34
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 277, 2, 4425401, 6093272, 73449707136, 72913734329, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_87_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_87_41)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_87_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_87_41)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_87_41.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (451059, 70602413, 25394628, 13088030263)
  | _ => (451059, 70602413, 25394628, 13088030263)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 34) (b.w - 13) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_271_87_41.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 34 13 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 34 13 6 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p34

namespace p35
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 278, 2, 4556472, 6093272, 59464681276, 59092570397, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_87_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_87_41)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_87_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_87_41)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_87_41.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (449085, 70067459, 25280633, 12943057729)
  | _ => (449085, 70067459, 25280633, 12943057729)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 35) (b.w - 13) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_270_87_41.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 35 13 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 35 13 6 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p35

namespace p36
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 279, 2, 4687543, 6093272, 38197486284, 37830002043, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_87_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_87_41)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_87_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_87_41)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_87_41.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (447111, 69534479, 25166638, 12799153129)
  | _ => (447111, 69534479, 25166638, 12799153129)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 36) (b.w - 13) (b.u - 6)
  | 0, _ => groupStats_269_87_41.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 36 13 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 36 13 6 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p36

namespace p37
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 280, 2, 4818614, 6093272, 26581072896, 26050914729, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_87_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_87_41)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_87_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_87_41)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_87_41.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (445137, 69003473, 25052643, 12656312515)
  | _ => (445137, 69003473, 25052643, 12656312515)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 37) (b.w - 13) (b.u - 6)
  | 0, _ => groupStats_268_87_41.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 37 13 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 37 13 6 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p37

namespace p38
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 282, 2, 4949685, 6093272, 7630672896, 7102865763, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_87_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_87_41)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_87_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_87_41)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_87_41.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (443163, 68474441, 24938648, 12514531939)
  | _ => (443163, 68474441, 24938648, 12514531939)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 38) (b.w - 13) (b.u - 6)
  | 0, _ => groupStats_267_87_41.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 38 13 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 38 13 6 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p38

namespace p39
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 284, 2, 5080756, 6093272, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_87_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_87_41)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_87_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_87_41)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_87_41.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (441189, 67947383, 24824653, 12373807453)
  | _ => (441189, 67947383, 24824653, 12373807453)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 39) (b.w - 13) (b.u - 6)
  | 0, _ => groupStats_266_87_41.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 39 13 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 39 13 6 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p39

namespace p40
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 284, 2, 5211827, 6093272, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_87_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_87_41)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_87_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_87_41)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_87_41.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (439215, 67422299, 24710658, 12234135109)
  | _ => (439215, 67422299, 24710658, 12234135109)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 40) (b.w - 13) (b.u - 6)
  | 0, _ => groupStats_265_87_41.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 40 13 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 40 13 6 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p40

namespace p41
private def book : Nat → BankSpec
  | 0 => ⟨346, 104, 50, 4100000, 958⟩
  | 1 => ⟨210, 71, 31, 3200000, 881⟩
  | _ => ⟨346, 104, 50, 4100000, 958⟩
private def bonds : List AQInterval := [⟨0, 322, 2, 5342898, 5883876, 135667345050, 134997193170, 0⟩, ⟨1, 177, 1, 5883877, 6093272, 12739056354, 12680448435, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_104_50, Koala7000.Anchor25QCert.HighRoute7040.tailRank_104_50)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_31)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_104_50, Koala7000.Anchor25QCert.HighRoute7040.tailRank_104_50)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_104_50.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_31.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (827475, 164010220, 55881465, 38701983760)
  | 1 => (230256, 28116160, 10490000, 4050029200)
  | _ => (827475, 164010220, 55881465, 38701983760)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_346_104_50.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_210_71_31.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_91_44, Koala7000.Anchor25QCert.UpperLow7040.tailRank_91_44)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_58_25, Koala7000.Anchor25QCert.RegularTail7040.tailRank_58_25)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_91_44, Koala7000.Anchor25QCert.UpperLow7040.tailRank_91_44)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_91_44.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_58_25.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (562680, 98220240, 33247650, 20428216200)
  | 1 => (124644, 12272351, 4625491, 1424287319)
  | _ => (562680, 98220240, 33247650, 20428216200)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 41) (b.w - 13) (b.u - 6)
  | 0, _ => groupStats_305_91_44.symm
  | 1, _ => groupStats_169_58_25.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 41 13 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 41 13 6 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p41

namespace p42
private def book : Nat → BankSpec
  | 0 => ⟨346, 104, 50, 4100000, 2050⟩
  | 1 => ⟨210, 71, 31, 3200000, 881⟩
  | _ => ⟨346, 104, 50, 4100000, 2050⟩
private def bonds : List AQInterval := [⟨0, 304, 2, 5473969, 5793773, 45451525686, 45020621886, 0⟩, ⟨1, 180, 1, 5793774, 6093272, 17142252454, 17081549963, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_104_50, Koala7000.Anchor25QCert.HighRoute7040.tailRank_104_50)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_31)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_104_50, Koala7000.Anchor25QCert.HighRoute7040.tailRank_104_50)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_104_50.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_31.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (827475, 164010220, 55881465, 38701983760)
  | 1 => (230256, 28116160, 10490000, 4050029200)
  | _ => (827475, 164010220, 55881465, 38701983760)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_346_104_50.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_210_71_31.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_91_44, Koala7000.Anchor25QCert.UpperLow7040.tailRank_91_44)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_58_25, Koala7000.Anchor25QCert.RegularTail7040.tailRank_58_25)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_91_44, Koala7000.Anchor25QCert.UpperLow7040.tailRank_91_44)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_91_44.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_58_25.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (560520, 97561440, 33117030, 20227282200)
  | 1 => (123760, 12122955, 4591730, 1399039395)
  | _ => (560520, 97561440, 33117030, 20227282200)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 42) (b.w - 13) (b.u - 6)
  | 0, _ => groupStats_304_91_44.symm
  | 1, _ => groupStats_168_58_25.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 42 13 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 42 13 6 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p42

namespace p43
private def book : Nat → BankSpec
  | 0 => ⟨191, 66, 30, 3200000, 1415⟩
  | _ => ⟨191, 66, 30, 3200000, 1415⟩
private def bonds : List AQInterval := [⟨0, 172, 1, 5605040, 6093272, 1548676394, 1499412664, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_66_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_66_30)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_66_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_66_30)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_66_30.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (182373, 20314517, 7742746, 2664654197)
  | _ => (182373, 20314517, 7742746, 2664654197)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.TailLow7040.groupStats_191_66_30.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.TailLow7040.baseRank_53_24, Koala7000.Anchor25QCert.TailLow7040.tailRank_53_24)
  | _ => (Koala7000.Anchor25QCert.TailLow7040.baseRank_53_24, Koala7000.Anchor25QCert.TailLow7040.tailRank_53_24)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.TailLow7040.rank_eq_53_24.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (91875, 7968500, 3123500, 811813250)
  | _ => (91875, 7968500, 3123500, 811813250)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 43) (b.w - 13) (b.u - 6)
  | 0, _ => groupStats_148_53_24.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 43 13 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 43 13 6 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p43

namespace p44
private def book : Nat → BankSpec
  | 0 => ⟨191, 66, 30, 3200000, 2257⟩
  | _ => ⟨191, 66, 30, 3200000, 2257⟩
private def bonds : List AQInterval := [⟨0, 173, 1, 5736111, 6093272, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_66_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_66_30)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_66_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_66_30)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_66_30.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (182373, 20314517, 7742746, 2664654197)
  | _ => (182373, 20314517, 7742746, 2664654197)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.TailLow7040.groupStats_191_66_30.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.TailLow7040.baseRank_53_24, Koala7000.Anchor25QCert.TailLow7040.tailRank_53_24)
  | _ => (Koala7000.Anchor25QCert.TailLow7040.baseRank_53_24, Koala7000.Anchor25QCert.TailLow7040.tailRank_53_24)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.TailLow7040.rank_eq_53_24.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (91125, 7857500, 3097225, 795385250)
  | _ => (91125, 7857500, 3097225, 795385250)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 44) (b.w - 13) (b.u - 6)
  | 0, _ => groupStats_147_53_24.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 44 13 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 44 13 6 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p44

theorem choose (d : Nat) (hd : 13 - 6 ≤ d) (hdHi : d ≤ 44)
    (hLive : lamStartExact d 13 2901 3100 ≤ 6093272) (hReg : Regular d 13 6) : HasBook d 13 6 := by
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
  | 42 => exact p42.offer
  | 43 => exact p43.offer
  | 44 => exact p44.offer
  | _ + 45 => omega

end R13H6

end Koala7000.Anchor25QCert.RegularHigh7040

end BundlePiece3

section BundlePiece4

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularHigh7040

namespace R14H1

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨377, 112, 54, 4100000, 223638⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨377, 112, 54, 4100000, 223638⟩
private def bonds : List AQInterval := [⟨0, 295, 3, 1669809, 4033249, 103849865330, 102595345330, 0⟩, ⟨1, 181, 1, 4033250, 6093272, 101436621395, 101353130707, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_112_54, tailRank_112_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_112_54, tailRank_112_54)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_112_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1044890, 225339290, 76041240, 57906843280)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1044890, 225339290, 76041240, 57906843280)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_377_112_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_98_53, tailRank_98_53)
  | 1 => (baseRank_61_33, tailRank_61_33)
  | _ => (baseRank_98_53, tailRank_98_53)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 1)
  | 0, _ => rank_eq_98_53.symm
  | 1, _ => rank_eq_61_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (790000, 162614375, 50443050, 40210664375)
  | 1 => (194928, 24917552, 7730656, 3828471232)
  | _ => (790000, 162614375, 50443050, 40210664375)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 14) (b.u - 1)
  | 0, _ => groupStats_364_98_53.symm
  | 1, _ => groupStats_226_61_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 13 14 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 14 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨377, 112, 54, 4100000, 223622⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨377, 112, 54, 4100000, 223622⟩
private def bonds : List AQInterval := [⟨0, 298, 3, 1800880, 4248421, 62849865330, 61599315330, 0⟩, ⟨1, 182, 1, 4248422, 6093272, 95087821395, 95005118355, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_112_54, tailRank_112_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_112_54, tailRank_112_54)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_112_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1044890, 225339290, 76041240, 57906843280)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1044890, 225339290, 76041240, 57906843280)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_377_112_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_98_53, tailRank_98_53)
  | 1 => (baseRank_61_33, tailRank_61_33)
  | _ => (baseRank_98_53, tailRank_98_53)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 1)
  | 0, _ => rank_eq_98_53.symm
  | 1, _ => rank_eq_61_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (787500, 161704375, 50280125, 39879424375)
  | 1 => (193936, 24693360, 7690480, 3777803840)
  | _ => (787500, 161704375, 50280125, 39879424375)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 14) (b.u - 1)
  | 0, _ => groupStats_363_98_53.symm
  | 1, _ => groupStats_225_61_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 14 14 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 14 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 3346⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨360, 122, 59, 4100000, 3346⟩
private def bonds : List AQInterval := [⟨0, 303, 3, 1931951, 4434637, 316099667611, 314697027576, 0⟩, ⟨1, 183, 1, 4434638, 6093272, 88739021395, 88657106003, 0⟩]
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
  | 0 => (baseRank_108_58, tailRank_108_58)
  | 1 => (baseRank_61_33, tailRank_61_33)
  | _ => (baseRank_108_58, tailRank_108_58)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 1)
  | 0, _ => rank_eq_108_58.symm
  | 1, _ => rank_eq_61_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (883300, 175456050, 61928460, 41350062050)
  | 1 => (192944, 24470160, 7650304, 3727583840)
  | _ => (883300, 175456050, 61928460, 41350062050)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 14) (b.u - 1)
  | 0, _ => groupStats_345_108_58.symm
  | 1, _ => groupStats_224_61_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 15 14 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 14 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 44547⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨360, 122, 59, 4100000, 44547⟩
private def bonds : List AQInterval := [⟨0, 305, 3, 2063022, 4597954, 266906544000, 265508667300, 0⟩, ⟨1, 184, 1, 4597955, 6093272, 82390221395, 82309093651, 0⟩]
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
  | 0 => (baseRank_108_58, tailRank_108_58)
  | 1 => (baseRank_61_33, tailRank_61_33)
  | _ => (baseRank_108_58, tailRank_108_58)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 1)
  | 0, _ => rank_eq_108_58.symm
  | 1, _ => rank_eq_61_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (880275, 174412425, 61711155, 40990011425)
  | 1 => (191952, 24247952, 7610128, 3677809248)
  | _ => (880275, 174412425, 61711155, 40990011425)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 14) (b.u - 1)
  | 0, _ => groupStats_344_108_58.symm
  | 1, _ => groupStats_223_61_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 16 14 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 16 14 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 66587⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨360, 122, 59, 4100000, 66587⟩
private def bonds : List AQInterval := [⟨0, 306, 3, 2194093, 4740926, 217296544000, 215903471000, 0⟩, ⟨1, 185, 1, 4740927, 6093272, 76041421395, 75961081299, 0⟩]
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
  | 0 => (baseRank_108_58, tailRank_108_58)
  | 1 => (baseRank_61_33, tailRank_61_33)
  | _ => (baseRank_108_58, tailRank_108_58)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 1)
  | 0, _ => rank_eq_108_58.symm
  | 1, _ => rank_eq_61_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (877250, 173371825, 61493850, 40632045025)
  | 1 => (190960, 24026736, 7569952, 3628478080)
  | _ => (877250, 173371825, 61493850, 40632045025)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 14) (b.u - 1)
  | 0, _ => groupStats_343_108_58.symm
  | 1, _ => groupStats_222_61_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 17 14 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 14 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 66588⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨360, 122, 59, 4100000, 66588⟩
private def bonds : List AQInterval := [⟨0, 308, 3, 2325164, 4881617, 167686544000, 166298274700, 0⟩, ⟨1, 186, 1, 4881618, 6093272, 69692621395, 69613068947, 0⟩]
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
  | 0 => (baseRank_108_58, tailRank_108_58)
  | 1 => (baseRank_61_33, tailRank_61_33)
  | _ => (baseRank_108_58, tailRank_108_58)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 1)
  | 0, _ => rank_eq_108_58.symm
  | 1, _ => rank_eq_61_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (874225, 172334250, 61276545, 40276156800)
  | 1 => (189968, 23806512, 7529776, 3579588352)
  | _ => (874225, 172334250, 61276545, 40276156800)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 14) (b.u - 1)
  | 0, _ => groupStats_342_108_58.symm
  | 1, _ => groupStats_221_61_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 18 14 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 18 14 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 6305⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 6305⟩
private def bonds : List AQInterval := [⟨0, 329, 3, 2456235, 4506948, 427179121866, 425996123798, 0⟩, ⟨1, 198, 1, 4506949, 6093272, 105590200869, 105498046053, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1373022, 306366690, 114703302, 80603311488)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1373022, 306366690, 114703302, 80603311488)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_115_61, tailRank_115_61)
  | 1 => (baseRank_61_33, tailRank_61_33)
  | _ => (baseRank_115_61, tailRank_115_61)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 1)
  | 0, _ => rank_eq_115_61.symm
  | 1, _ => rank_eq_61_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1055687, 222038181, 78808660, 55373039959)
  | 1 => (188976, 23587280, 7489600, 3531138080)
  | _ => (1055687, 222038181, 78808660, 55373039959)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 14) (b.u - 1)
  | 0, _ => groupStats_365_115_61.symm
  | 1, _ => groupStats_220_61_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 19 14 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 19 14 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 6308⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 6308⟩
private def bonds : List AQInterval := [⟨0, 325, 3, 2587306, 4793055, 340923808344, 339783295231, 0⟩, ⟨1, 202, 1, 4793056, 6093272, 104386996525, 104293266413, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1373022, 306366690, 114703302, 80603311488)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1373022, 306366690, 114703302, 80603311488)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_115_61, tailRank_115_61)
  | 1 => (baseRank_61_33, tailRank_61_33)
  | _ => (baseRank_115_61, tailRank_115_61)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 1)
  | 0, _ => rank_eq_115_61.symm
  | 1, _ => rank_eq_61_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1052265, 220789151, 78546877, 54917144009)
  | 1 => (187984, 23369040, 7449424, 3483125280)
  | _ => (1052265, 220789151, 78546877, 54917144009)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 14) (b.u - 1)
  | 0, _ => groupStats_364_115_61.symm
  | 1, _ => groupStats_219_61_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 20 14 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 14 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 44530⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 44530⟩
private def bonds : List AQInterval := [⟨0, 328, 3, 2718377, 5002001, 283434208344, 282299129367, 0⟩, ⟨1, 203, 1, 5002002, 6093272, 98038196525, 97945254061, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1373022, 306366690, 114703302, 80603311488)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1373022, 306366690, 114703302, 80603311488)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_115_61, tailRank_115_61)
  | 1 => (baseRank_61_33, tailRank_61_33)
  | _ => (baseRank_115_61, tailRank_115_61)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 1)
  | 0, _ => rank_eq_115_61.symm
  | 1, _ => rank_eq_61_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1048843, 219543543, 78285094, 54463742697)
  | 1 => (186992, 23151792, 7409248, 3435547968)
  | _ => (1048843, 219543543, 78285094, 54463742697)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 14) (b.u - 1)
  | 0, _ => groupStats_363_115_61.symm
  | 1, _ => groupStats_218_61_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 21 14 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 14 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 66541⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 66541⟩
private def bonds : List AQInterval := [⟨0, 330, 3, 2849448, 5189724, 262991480934, 261331352386, 0⟩, ⟨1, 205, 1, 5189725, 6093272, 93430195085, 93337252621, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1373022, 306366690, 114703302, 80603311488)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1373022, 306366690, 114703302, 80603311488)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_115_61, tailRank_115_61)
  | 1 => (baseRank_61_33, tailRank_61_33)
  | _ => (baseRank_115_61, tailRank_115_61)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 1)
  | 0, _ => rank_eq_115_61.symm
  | 1, _ => rank_eq_61_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1045421, 218301357, 78023311, 54012829179)
  | 1 => (186000, 22935536, 7369072, 3388404160)
  | _ => (1045421, 218301357, 78023311, 54012829179)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 14) (b.u - 1)
  | 0, _ => groupStats_362_115_61.symm
  | 1, _ => groupStats_217_61_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 22 14 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 14 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 4234⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 4234⟩
private def bonds : List AQInterval := [⟨0, 326, 3, 2980519, 5352999, 204990870974, 203847186522, 0⟩, ⟨1, 207, 1, 5353000, 6093272, 88838193650, 88745251186, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1373022, 306366690, 114703302, 80603311488)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1373022, 306366690, 114703302, 80603311488)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_115_61, tailRank_115_61)
  | 1 => (baseRank_61_33, tailRank_61_33)
  | _ => (baseRank_115_61, tailRank_115_61)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 1)
  | 0, _ => rank_eq_115_61.symm
  | 1, _ => rank_eq_61_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1041999, 217062593, 77761528, 53564396611)
  | 1 => (185008, 22720272, 7328896, 3341691872)
  | _ => (1041999, 217062593, 77761528, 53564396611)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 14) (b.u - 1)
  | 0, _ => groupStats_361_115_61.symm
  | 1, _ => groupStats_216_61_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 23 14 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 14 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 99567⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 99567⟩
private def bonds : List AQInterval := [⟨0, 333, 3, 3111590, 5498858, 148012280934, 146363020658, 0⟩, ⟨1, 200, 1, 5498859, 6093272, 68796605243, 68710751611, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1373022, 306366690, 114703302, 80603311488)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1373022, 306366690, 114703302, 80603311488)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_115_61, tailRank_115_61)
  | 1 => (baseRank_61_33, tailRank_61_33)
  | _ => (baseRank_115_61, tailRank_115_61)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 1)
  | 0, _ => rank_eq_115_61.symm
  | 1, _ => rank_eq_61_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1038577, 215827251, 77499745, 53118438149)
  | 1 => (184016, 22506000, 7288720, 3295409120)
  | _ => (1038577, 215827251, 77499745, 53118438149)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 14) (b.u - 1)
  | 0, _ => groupStats_360_115_61.symm
  | 1, _ => groupStats_215_61_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 24 14 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 14 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 9212⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 9212⟩
private def bonds : List AQInterval := [⟨0, 329, 3, 3242661, 5639697, 78218108836, 77142323000, 0⟩, ⟨1, 201, 1, 5639698, 6093272, 62447805243, 62362739259, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1373022, 306366690, 114703302, 80603311488)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1373022, 306366690, 114703302, 80603311488)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_115_61, tailRank_115_61)
  | 1 => (baseRank_61_33, tailRank_61_33)
  | _ => (baseRank_115_61, tailRank_115_61)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 1)
  | 0, _ => rank_eq_115_61.symm
  | 1, _ => rank_eq_61_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1035155, 214595331, 77237962, 52674946949)
  | 1 => (183024, 22292720, 7248544, 3249553920)
  | _ => (1035155, 214595331, 77237962, 52674946949)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 14) (b.u - 1)
  | 0, _ => groupStats_359_115_61.symm
  | 1, _ => groupStats_214_61_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 25 14 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 14 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p25

namespace p26
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 13563⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 13563⟩
private def bonds : List AQInterval := [⟨0, 331, 3, 3373732, 5761740, 33033080934, 31394688930, 0⟩, ⟨1, 202, 1, 5761741, 6093272, 56099005243, 56014726907, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1373022, 306366690, 114703302, 80603311488)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1373022, 306366690, 114703302, 80603311488)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_115_61, tailRank_115_61)
  | 1 => (baseRank_61_33, tailRank_61_33)
  | _ => (baseRank_115_61, tailRank_115_61)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 1)
  | 0, _ => rank_eq_115_61.symm
  | 1, _ => rank_eq_61_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1031733, 213366833, 76976179, 52233916167)
  | 1 => (182032, 22080432, 7208368, 3204124288)
  | _ => (1031733, 213366833, 76976179, 52233916167)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 26) (b.w - 14) (b.u - 1)
  | 0, _ => groupStats_358_115_61.symm
  | 1, _ => groupStats_213_61_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 26 14 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 26 14 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p26

namespace p27
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 20077⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 20077⟩
private def bonds : List AQInterval := [⟨0, 340, 3, 3504803, 5853021, 0, 0, 0⟩, ⟨1, 202, 1, 5853022, 6093272, 56099005243, 56014726907, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1373022, 306366690, 114703302, 80603311488)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1373022, 306366690, 114703302, 80603311488)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_115_61, tailRank_115_61)
  | 1 => (baseRank_61_33, tailRank_61_33)
  | _ => (baseRank_115_61, tailRank_115_61)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 1)
  | 0, _ => rank_eq_115_61.symm
  | 1, _ => rank_eq_61_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1028311, 212141757, 76714396, 51795338959)
  | 1 => (181040, 21869136, 7168192, 3159118240)
  | _ => (1028311, 212141757, 76714396, 51795338959)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 27) (b.w - 14) (b.u - 1)
  | 0, _ => groupStats_357_115_61.symm
  | 1, _ => groupStats_212_61_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 27 14 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 27 14 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p27

namespace p28
private def book : Nat → BankSpec
  | 0 => ⟨191, 55, 25, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨191, 55, 25, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 162, 1, 3635874, 5881555, 0, 0, 0⟩, ⟨1, 202, 1, 5881556, 6093272, 56099005243, 56014726907, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.TailLow7040.baseRank_55_25, Koala7000.Anchor25QCert.TailLow7040.tailRank_55_25)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.TailLow7040.baseRank_55_25, Koala7000.Anchor25QCert.TailLow7040.tailRank_55_25)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.TailLow7040.rank_eq_55_25.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (132587, 14430221, 4712500, 1878510751)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (132587, 14430221, 4712500, 1878510751)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.TailLow7040.groupStats_191_55_25.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_41_24, tailRank_41_24)
  | 1 => (baseRank_61_33, tailRank_61_33)
  | _ => (baseRank_41_24, tailRank_41_24)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 1)
  | 0, _ => rank_eq_41_24.symm
  | 1, _ => rank_eq_61_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (66297, 6064982, 1765533, 671143088)
  | 1 => (180048, 21658832, 7128016, 3114533792)
  | _ => (66297, 6064982, 1765533, 671143088)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 28) (b.w - 14) (b.u - 1)
  | 0, _ => groupStats_163_41_24.symm
  | 1, _ => groupStats_211_61_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 28 14 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 28 14 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p28

namespace p29
private def book : Nat → BankSpec
  | 0 => ⟨334, 99, 47, 4100000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨334, 99, 47, 4100000, 1500⟩
private def bonds : List AQInterval := [⟨0, 286, 2, 3766945, 5810988, 55023192185, 54441172461, 0⟩, ⟨1, 204, 1, 5810989, 6093272, 59455802324, 59369948692, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_99_47, Koala7000.Anchor25QCert.HighRoute7040.tailRank_99_47)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_99_47, Koala7000.Anchor25QCert.HighRoute7040.tailRank_99_47)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_99_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (726312, 138728560, 46677192, 31585420808)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (726312, 138728560, 46677192, 31585420808)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_334_99_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_85_46, tailRank_85_46)
  | 1 => (baseRank_61_33, tailRank_61_33)
  | _ => (baseRank_85_46, tailRank_85_46)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 1)
  | 0, _ => rank_eq_85_46.symm
  | 1, _ => rank_eq_61_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (498542, 86323446, 27571170, 17909997424)
  | 1 => (179056, 21449520, 7087840, 3070368960)
  | _ => (498542, 86323446, 27571170, 17909997424)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 29) (b.w - 14) (b.u - 1)
  | 0, _ => groupStats_305_85_46.symm
  | 1, _ => groupStats_210_61_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 29 14 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 29 14 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p29

namespace p30
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 275, 2, 3898016, 6093272, 52318319342, 51784968148, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_86_46, tailRank_86_46)
  | _ => (baseRank_86_46, tailRank_86_46)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 1)
  | 0, _ => rank_eq_86_46.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (451088, 71410812, 25164546, 13418142540)
  | _ => (451088, 71410812, 25164546, 13418142540)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 30) (b.w - 14) (b.u - 1)
  | 0, _ => groupStats_275_86_46.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 30 14 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 30 14 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p30

namespace p31
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 277, 2, 4029087, 6093272, 47987579155, 47454765243, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_86_46, tailRank_86_46)
  | _ => (baseRank_86_46, tailRank_86_46)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 1)
  | 0, _ => rank_eq_86_46.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (449152, 70878412, 25053864, 13271732540)
  | _ => (449152, 70878412, 25053864, 13271732540)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 31) (b.w - 14) (b.u - 1)
  | 0, _ => groupStats_274_86_46.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 31 14 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 31 14 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 279, 2, 4160158, 6093272, 39881778654, 39349970368, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_86_46, tailRank_86_46)
  | _ => (baseRank_86_46, tailRank_86_46)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 1)
  | 0, _ => rank_eq_86_46.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (447216, 70347948, 24943182, 13126385404)
  | _ => (447216, 70347948, 24943182, 13126385404)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 32) (b.w - 14) (b.u - 1)
  | 0, _ => groupStats_273_86_46.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 32 14 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 32 14 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p32

namespace p33
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 282, 2, 4291229, 6093272, 27909362718, 27379039760, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_86_46, tailRank_86_46)
  | _ => (baseRank_86_46, tailRank_86_46)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 1)
  | 0, _ => rank_eq_86_46.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (445280, 69819420, 24832500, 12982097260)
  | _ => (445280, 69819420, 24832500, 12982097260)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 33) (b.w - 14) (b.u - 1)
  | 0, _ => groupStats_272_86_46.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 33 14 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 33 14 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p33

namespace p34
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 285, 2, 4422300, 6093272, 9368272896, 8840250192, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_86_46, tailRank_86_46)
  | _ => (baseRank_86_46, tailRank_86_46)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 1)
  | 0, _ => rank_eq_86_46.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (443344, 69292828, 24721818, 12838864236)
  | _ => (443344, 69292828, 24721818, 12838864236)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 34) (b.w - 14) (b.u - 1)
  | 0, _ => groupStats_271_86_46.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 34 14 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 34 14 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p34

namespace p35
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 283, 2, 4553371, 6093272, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_86_46, tailRank_86_46)
  | _ => (baseRank_86_46, tailRank_86_46)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 1)
  | 0, _ => rank_eq_86_46.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (441408, 68768172, 24611136, 12696682460)
  | _ => (441408, 68768172, 24611136, 12696682460)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 35) (b.w - 14) (b.u - 1)
  | 0, _ => groupStats_270_86_46.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 35 14 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 35 14 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p35

namespace p36
private def book : Nat → BankSpec
  | 0 => ⟨346, 104, 50, 4100000, 2050⟩
  | 1 => ⟨239, 75, 34, 3200000, 881⟩
  | _ => ⟨346, 104, 50, 4100000, 2050⟩
private def bonds : List AQInterval := [⟨0, 315, 2, 4684442, 5776170, 130567420194, 130086394350, 0⟩, ⟨1, 201, 1, 5776171, 6093272, 54431806706, 54348316018, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_104_50, Koala7000.Anchor25QCert.HighRoute7040.tailRank_104_50)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_104_50, Koala7000.Anchor25QCert.HighRoute7040.tailRank_104_50)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_104_50.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (827475, 164010220, 55881465, 38701983760)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (827475, 164010220, 55881465, 38701983760)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_346_104_50.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_90_49, tailRank_90_49)
  | 1 => (baseRank_61_33, tailRank_61_33)
  | _ => (baseRank_90_49, tailRank_90_49)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 1)
  | 0, _ => rank_eq_90_49.symm
  | 1, _ => rank_eq_61_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (562856, 99533995, 32933700, 21019029435)
  | 1 => (172112, 20012112, 6806608, 2772797728)
  | _ => (562856, 99533995, 32933700, 21019029435)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 36) (b.w - 14) (b.u - 1)
  | 0, _ => groupStats_310_90_49.symm
  | 1, _ => groupStats_203_61_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 36 14 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 36 14 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p36

namespace p37
private def book : Nat → BankSpec
  | 0 => ⟨346, 104, 50, 4100000, 2050⟩
  | 1 => ⟨210, 71, 31, 3200000, 881⟩
  | _ => ⟨346, 104, 50, 4100000, 2050⟩
private def bonds : List AQInterval := [⟨0, 297, 2, 4815513, 5449770, 74959220079, 74523233091, 0⟩, ⟨1, 176, 1, 5449771, 6093272, 20579055051, 20518957191, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_104_50, Koala7000.Anchor25QCert.HighRoute7040.tailRank_104_50)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_31)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_104_50, Koala7000.Anchor25QCert.HighRoute7040.tailRank_104_50)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_104_50.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_31.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (827475, 164010220, 55881465, 38701983760)
  | 1 => (230256, 28116160, 10490000, 4050029200)
  | _ => (827475, 164010220, 55881465, 38701983760)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_346_104_50.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_210_71_31.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_90_49, tailRank_90_49)
  | 1 => (baseRank_57_30, tailRank_57_30)
  | _ => (baseRank_90_49, tailRank_90_49)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 1)
  | 0, _ => rank_eq_90_49.symm
  | 1, _ => rank_eq_57_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (560740, 98878035, 32807085, 20815681835)
  | 1 => (126585, 12690400, 4663055, 1504687910)
  | _ => (560740, 98878035, 32807085, 20815681835)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 37) (b.w - 14) (b.u - 1)
  | 0, _ => groupStats_309_90_49.symm
  | 1, _ => groupStats_173_57_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 37 14 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 37 14 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p37

namespace p38
private def book : Nat → BankSpec
  | 0 => ⟨377, 112, 54, 4100000, 2089⟩
  | 1 => ⟨217, 63, 28, 3200000, 2280⟩
  | _ => ⟨377, 112, 54, 4100000, 2089⟩
private def bonds : List AQInterval := [⟨0, 329, 2, 4946584, 5350931, 274719082061, 274129559293, 0⟩, ⟨1, 182, 1, 5350932, 6093272, 5932673154, 5881579254, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_112_54, tailRank_112_54)
  | 1 => (Koala7000.Anchor25QCert.TailLow7040.baseRank_63_28, Koala7000.Anchor25QCert.TailLow7040.tailRank_63_28)
  | _ => (baseRank_112_54, tailRank_112_54)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_112_54.symm
  | 1, _ => Koala7000.Anchor25QCert.TailLow7040.rank_eq_63_28.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1044890, 225339290, 76041240, 57906843280)
  | 1 => (194706, 24099348, 7916188, 3564468474)
  | _ => (1044890, 225339290, 76041240, 57906843280)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_377_112_54.symm
  | 1, _ => Koala7000.Anchor25QCert.TailLow7040.groupStats_217_63_28.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_98_53, tailRank_98_53)
  | 1 => (baseRank_49_27, tailRank_49_27)
  | _ => (baseRank_98_53, tailRank_98_53)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 1)
  | 0, _ => rank_eq_98_53.symm
  | 1, _ => rank_eq_49_27.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (727500, 140614375, 46369925, 32463414375)
  | 1 => (101075, 10249200, 3214575, 1248406900)
  | _ => (727500, 140614375, 46369925, 32463414375)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 38) (b.w - 14) (b.u - 1)
  | 0, _ => groupStats_339_98_53.symm
  | 1, _ => groupStats_179_49_27.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 38 14 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 38 14 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p38

namespace p39
private def book : Nat → BankSpec
  | 0 => ⟨377, 112, 54, 4100000, 2089⟩
  | 1 => ⟨217, 63, 28, 3200000, 2280⟩
  | _ => ⟨377, 112, 54, 4100000, 2089⟩
private def bonds : List AQInterval := [⟨0, 331, 2, 5077655, 5327313, 243969082061, 243382536793, 0⟩, ⟨1, 187, 1, 5327314, 6093272, 10047867940, 9994193540, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_112_54, tailRank_112_54)
  | 1 => (Koala7000.Anchor25QCert.TailLow7040.baseRank_63_28, Koala7000.Anchor25QCert.TailLow7040.tailRank_63_28)
  | _ => (baseRank_112_54, tailRank_112_54)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_112_54.symm
  | 1, _ => Koala7000.Anchor25QCert.TailLow7040.rank_eq_63_28.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1044890, 225339290, 76041240, 57906843280)
  | 1 => (194706, 24099348, 7916188, 3564468474)
  | _ => (1044890, 225339290, 76041240, 57906843280)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_377_112_54.symm
  | 1, _ => Koala7000.Anchor25QCert.TailLow7040.groupStats_217_63_28.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_98_53, tailRank_98_53)
  | 1 => (baseRank_49_27, tailRank_49_27)
  | _ => (baseRank_98_53, tailRank_98_53)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 1)
  | 0, _ => rank_eq_98_53.symm
  | 1, _ => rank_eq_49_27.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (725000, 139766875, 46207000, 32176111875)
  | 1 => (100425, 10132850, 3193450, 1227580250)
  | _ => (725000, 139766875, 46207000, 32176111875)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 39) (b.w - 14) (b.u - 1)
  | 0, _ => groupStats_338_98_53.symm
  | 1, _ => groupStats_178_49_27.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 39 14 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 39 14 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p39

namespace p40
private def book : Nat → BankSpec
  | 0 => ⟨377, 112, 54, 4100000, 13546⟩
  | _ => ⟨377, 112, 54, 4100000, 13546⟩
private def bonds : List AQInterval := [⟨0, 327, 2, 5208726, 6093272, 188123020884, 187557295884, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_112_54, tailRank_112_54)
  | _ => (baseRank_112_54, tailRank_112_54)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_112_54.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1044890, 225339290, 76041240, 57906843280)
  | _ => (1044890, 225339290, 76041240, 57906843280)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_377_112_54.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_98_53, tailRank_98_53)
  | _ => (baseRank_98_53, tailRank_98_53)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 1)
  | 0, _ => rank_eq_98_53.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (722500, 138921875, 46044075, 31890501875)
  | _ => (722500, 138921875, 46044075, 31890501875)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 40) (b.w - 14) (b.u - 1)
  | 0, _ => groupStats_337_98_53.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 40 14 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 40 14 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p40

namespace p41
private def book : Nat → BankSpec
  | 0 => ⟨377, 112, 54, 4100000, 9148⟩
  | _ => ⟨377, 112, 54, 4100000, 9148⟩
private def bonds : List AQInterval := [⟨0, 327, 2, 5339797, 6093272, 188118920884, 187553196281, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_112_54, tailRank_112_54)
  | _ => (baseRank_112_54, tailRank_112_54)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_112_54.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1044890, 225339290, 76041240, 57906843280)
  | _ => (1044890, 225339290, 76041240, 57906843280)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_377_112_54.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_98_53, tailRank_98_53)
  | _ => (baseRank_98_53, tailRank_98_53)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 1)
  | 0, _ => rank_eq_98_53.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (720000, 138079375, 45881150, 31606579375)
  | _ => (720000, 138079375, 45881150, 31606579375)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 41) (b.w - 14) (b.u - 1)
  | 0, _ => groupStats_336_98_53.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 41 14 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 41 14 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p41

namespace p42
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 20080⟩
  | 1 => ⟨239, 75, 34, 3200000, 881⟩
  | _ => ⟨360, 122, 59, 4100000, 20080⟩
private def bonds : List AQInterval := [⟨0, 323, 2, 5470868, 6020826, 277330654316, 276690163894, 0⟩, ⟨1, 204, 1, 6020827, 6093272, 51420603782, 51336325843, 0⟩]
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
  | 0 => (baseRank_108_58, tailRank_108_58)
  | 1 => (baseRank_61_33, tailRank_61_33)
  | _ => (baseRank_108_58, tailRank_108_58)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 1)
  | 0, _ => rank_eq_108_58.symm
  | 1, _ => rank_eq_61_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (801625, 148339950, 56061225, 32342561900)
  | 1 => (166160, 18818736, 6565552, 2533508480)
  | _ => (801625, 148339950, 56061225, 32342561900)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 42) (b.w - 14) (b.u - 1)
  | 0, _ => groupStats_318_108_58.symm
  | 1, _ => groupStats_197_61_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 42 14 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 42 14 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p42

namespace p43
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 29889⟩
  | _ => ⟨360, 122, 59, 4100000, 29889⟩
private def bonds : List AQInterval := [⟨0, 321, 2, 5601939, 6093272, 217847884299, 217225056804, 0⟩]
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
  | 0 => (baseRank_108_58, tailRank_108_58)
  | _ => (baseRank_108_58, tailRank_108_58)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 1)
  | 0, _ => rank_eq_108_58.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (798600, 147378000, 55843920, 32036661800)
  | _ => (798600, 147378000, 55843920, 32036661800)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 43) (b.w - 14) (b.u - 1)
  | 0, _ => groupStats_317_108_58.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 43 14 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 43 14 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p43

namespace p44
private def book : Nat → BankSpec
  | 0 => ⟨217, 68, 31, 3200000, 2285⟩
  | _ => ⟨217, 68, 31, 3200000, 2285⟩
private def bonds : List AQInterval := [⟨0, 190, 1, 5733010, 6093272, 11753449270, 11692151279, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_31)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_31.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (223744, 27954928, 9821536, 4146890448)
  | _ => (223744, 27954928, 9821536, 4146890448)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_217_68_31.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_54_30, tailRank_54_30)
  | _ => (baseRank_54_30, tailRank_54_30)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 1)
  | 0, _ => rank_eq_54_30.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (115248, 11473644, 4028094, 1357291964)
  | _ => (115248, 11473644, 4028094, 1357291964)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 44) (b.w - 14) (b.u - 1)
  | 0, _ => groupStats_173_54_30.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 44 14 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 44 14 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p44

theorem choose (d : Nat) (hd : 14 - 1 ≤ d) (hdHi : d ≤ 44)
    (hLive : lamStartExact d 14 2901 3100 ≤ 6093272) (hReg : Regular d 14 1) : HasBook d 14 1 := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => omega
  | 8 => omega
  | 9 => omega
  | 10 => omega
  | 11 => omega
  | 12 => omega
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
  | 42 => exact p42.offer
  | 43 => exact p43.offer
  | 44 => exact p44.offer
  | _ + 45 => omega

end R14H1

end Koala7000.Anchor25QCert.RegularHigh7040

end BundlePiece4

section BundlePiece5

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularHigh7040

namespace R14H2

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨377, 112, 54, 4100000, 223634⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨377, 112, 54, 4100000, 223634⟩
private def bonds : List AQInterval := [⟨0, 293, 3, 1538738, 3747762, 144849865330, 143591375330, 0⟩, ⟨1, 179, 1, 3747763, 6093272, 114134221395, 114049155411, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_112_54, tailRank_112_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_112_54, tailRank_112_54)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_112_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1044890, 225339290, 76041240, 57906843280)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1044890, 225339290, 76041240, 57906843280)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_377_112_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_98_52, tailRank_98_52)
  | 1 => (baseRank_61_32, tailRank_61_32)
  | _ => (baseRank_98_52, tailRank_98_52)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 2)
  | 0, _ => rank_eq_98_52.symm
  | 1, _ => rank_eq_61_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (792500, 163526875, 50605975, 40543726875)
  | 1 => (195920, 25142736, 7770832, 3879588000)
  | _ => (792500, 163526875, 50605975, 40543726875)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 14) (b.u - 2)
  | 0, _ => groupStats_365_98_52.symm
  | 1, _ => groupStats_227_61_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 12 14 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 14 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨377, 112, 54, 4100000, 223638⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨377, 112, 54, 4100000, 223638⟩
private def bonds : List AQInterval := [⟨0, 295, 3, 1669809, 4033249, 103849865330, 102595345330, 0⟩, ⟨1, 181, 1, 4033250, 6093272, 101436621395, 101353130707, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_112_54, tailRank_112_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_112_54, tailRank_112_54)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_112_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1044890, 225339290, 76041240, 57906843280)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1044890, 225339290, 76041240, 57906843280)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_377_112_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_98_52, tailRank_98_52)
  | 1 => (baseRank_61_32, tailRank_61_32)
  | _ => (baseRank_98_52, tailRank_98_52)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 2)
  | 0, _ => rank_eq_98_52.symm
  | 1, _ => rank_eq_61_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (790000, 162614375, 50443050, 40210664375)
  | 1 => (194928, 24917552, 7730656, 3828471232)
  | _ => (790000, 162614375, 50443050, 40210664375)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 14) (b.u - 2)
  | 0, _ => groupStats_364_98_52.symm
  | 1, _ => groupStats_226_61_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 13 14 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 14 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨377, 112, 54, 4100000, 223622⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨377, 112, 54, 4100000, 223622⟩
private def bonds : List AQInterval := [⟨0, 298, 3, 1800880, 4248421, 62849865330, 61599315330, 0⟩, ⟨1, 182, 1, 4248422, 6093272, 95087821395, 95005118355, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_112_54, tailRank_112_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_112_54, tailRank_112_54)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_112_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1044890, 225339290, 76041240, 57906843280)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1044890, 225339290, 76041240, 57906843280)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_377_112_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_98_52, tailRank_98_52)
  | 1 => (baseRank_61_32, tailRank_61_32)
  | _ => (baseRank_98_52, tailRank_98_52)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 2)
  | 0, _ => rank_eq_98_52.symm
  | 1, _ => rank_eq_61_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (787500, 161704375, 50280125, 39879424375)
  | 1 => (193936, 24693360, 7690480, 3777803840)
  | _ => (787500, 161704375, 50280125, 39879424375)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 14) (b.u - 2)
  | 0, _ => groupStats_363_98_52.symm
  | 1, _ => groupStats_225_61_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 14 14 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 14 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 3346⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨360, 122, 59, 4100000, 3346⟩
private def bonds : List AQInterval := [⟨0, 303, 3, 1931951, 4434637, 316099667611, 314697027576, 0⟩, ⟨1, 183, 1, 4434638, 6093272, 88739021395, 88657106003, 0⟩]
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
  | 0 => (baseRank_108_57, tailRank_108_57)
  | 1 => (baseRank_61_32, tailRank_61_32)
  | _ => (baseRank_108_57, tailRank_108_57)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 2)
  | 0, _ => rank_eq_108_57.symm
  | 1, _ => rank_eq_61_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (883300, 175456050, 61928460, 41350062050)
  | 1 => (192944, 24470160, 7650304, 3727583840)
  | _ => (883300, 175456050, 61928460, 41350062050)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 14) (b.u - 2)
  | 0, _ => groupStats_345_108_57.symm
  | 1, _ => groupStats_224_61_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 15 14 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 14 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 44547⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨360, 122, 59, 4100000, 44547⟩
private def bonds : List AQInterval := [⟨0, 305, 3, 2063022, 4597954, 266906544000, 265508667300, 0⟩, ⟨1, 184, 1, 4597955, 6093272, 82390221395, 82309093651, 0⟩]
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
  | 0 => (baseRank_108_57, tailRank_108_57)
  | 1 => (baseRank_61_32, tailRank_61_32)
  | _ => (baseRank_108_57, tailRank_108_57)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 2)
  | 0, _ => rank_eq_108_57.symm
  | 1, _ => rank_eq_61_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (880275, 174412425, 61711155, 40990011425)
  | 1 => (191952, 24247952, 7610128, 3677809248)
  | _ => (880275, 174412425, 61711155, 40990011425)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 14) (b.u - 2)
  | 0, _ => groupStats_344_108_57.symm
  | 1, _ => groupStats_223_61_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 16 14 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 16 14 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 66587⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨360, 122, 59, 4100000, 66587⟩
private def bonds : List AQInterval := [⟨0, 306, 3, 2194093, 4740926, 217296544000, 215903471000, 0⟩, ⟨1, 185, 1, 4740927, 6093272, 76041421395, 75961081299, 0⟩]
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
  | 0 => (baseRank_108_57, tailRank_108_57)
  | 1 => (baseRank_61_32, tailRank_61_32)
  | _ => (baseRank_108_57, tailRank_108_57)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 2)
  | 0, _ => rank_eq_108_57.symm
  | 1, _ => rank_eq_61_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (877250, 173371825, 61493850, 40632045025)
  | 1 => (190960, 24026736, 7569952, 3628478080)
  | _ => (877250, 173371825, 61493850, 40632045025)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 14) (b.u - 2)
  | 0, _ => groupStats_343_108_57.symm
  | 1, _ => groupStats_222_61_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 17 14 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 14 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 66588⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨360, 122, 59, 4100000, 66588⟩
private def bonds : List AQInterval := [⟨0, 308, 3, 2325164, 4881617, 167686544000, 166298274700, 0⟩, ⟨1, 186, 1, 4881618, 6093272, 69692621395, 69613068947, 0⟩]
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
  | 0 => (baseRank_108_57, tailRank_108_57)
  | 1 => (baseRank_61_32, tailRank_61_32)
  | _ => (baseRank_108_57, tailRank_108_57)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 2)
  | 0, _ => rank_eq_108_57.symm
  | 1, _ => rank_eq_61_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (874225, 172334250, 61276545, 40276156800)
  | 1 => (189968, 23806512, 7529776, 3579588352)
  | _ => (874225, 172334250, 61276545, 40276156800)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 14) (b.u - 2)
  | 0, _ => groupStats_342_108_57.symm
  | 1, _ => groupStats_221_61_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 18 14 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 18 14 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 6305⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 6305⟩
private def bonds : List AQInterval := [⟨0, 329, 3, 2456235, 4506948, 427179121866, 425996123798, 0⟩, ⟨1, 198, 1, 4506949, 6093272, 105590200869, 105498046053, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1373022, 306366690, 114703302, 80603311488)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1373022, 306366690, 114703302, 80603311488)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_115_60, tailRank_115_60)
  | 1 => (baseRank_61_32, tailRank_61_32)
  | _ => (baseRank_115_60, tailRank_115_60)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 2)
  | 0, _ => rank_eq_115_60.symm
  | 1, _ => rank_eq_61_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1055687, 222038181, 78808660, 55373039959)
  | 1 => (188976, 23587280, 7489600, 3531138080)
  | _ => (1055687, 222038181, 78808660, 55373039959)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 14) (b.u - 2)
  | 0, _ => groupStats_365_115_60.symm
  | 1, _ => groupStats_220_61_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 19 14 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 19 14 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 6308⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 6308⟩
private def bonds : List AQInterval := [⟨0, 325, 3, 2587306, 4793055, 340923808344, 339783295231, 0⟩, ⟨1, 202, 1, 4793056, 6093272, 104386996525, 104293266413, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1373022, 306366690, 114703302, 80603311488)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1373022, 306366690, 114703302, 80603311488)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_115_60, tailRank_115_60)
  | 1 => (baseRank_61_32, tailRank_61_32)
  | _ => (baseRank_115_60, tailRank_115_60)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 2)
  | 0, _ => rank_eq_115_60.symm
  | 1, _ => rank_eq_61_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1052265, 220789151, 78546877, 54917144009)
  | 1 => (187984, 23369040, 7449424, 3483125280)
  | _ => (1052265, 220789151, 78546877, 54917144009)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 14) (b.u - 2)
  | 0, _ => groupStats_364_115_60.symm
  | 1, _ => groupStats_219_61_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 20 14 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 14 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 44530⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 44530⟩
private def bonds : List AQInterval := [⟨0, 328, 3, 2718377, 5002001, 283434208344, 282299129367, 0⟩, ⟨1, 203, 1, 5002002, 6093272, 98038196525, 97945254061, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1373022, 306366690, 114703302, 80603311488)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1373022, 306366690, 114703302, 80603311488)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_115_60, tailRank_115_60)
  | 1 => (baseRank_61_32, tailRank_61_32)
  | _ => (baseRank_115_60, tailRank_115_60)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 2)
  | 0, _ => rank_eq_115_60.symm
  | 1, _ => rank_eq_61_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1048843, 219543543, 78285094, 54463742697)
  | 1 => (186992, 23151792, 7409248, 3435547968)
  | _ => (1048843, 219543543, 78285094, 54463742697)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 14) (b.u - 2)
  | 0, _ => groupStats_363_115_60.symm
  | 1, _ => groupStats_218_61_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 21 14 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 14 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 66541⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 66541⟩
private def bonds : List AQInterval := [⟨0, 330, 3, 2849448, 5189724, 262991480934, 261331352386, 0⟩, ⟨1, 205, 1, 5189725, 6093272, 93430195085, 93337252621, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1373022, 306366690, 114703302, 80603311488)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1373022, 306366690, 114703302, 80603311488)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_115_60, tailRank_115_60)
  | 1 => (baseRank_61_32, tailRank_61_32)
  | _ => (baseRank_115_60, tailRank_115_60)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 2)
  | 0, _ => rank_eq_115_60.symm
  | 1, _ => rank_eq_61_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1045421, 218301357, 78023311, 54012829179)
  | 1 => (186000, 22935536, 7369072, 3388404160)
  | _ => (1045421, 218301357, 78023311, 54012829179)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 14) (b.u - 2)
  | 0, _ => groupStats_362_115_60.symm
  | 1, _ => groupStats_217_61_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 22 14 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 14 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 4234⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 4234⟩
private def bonds : List AQInterval := [⟨0, 326, 3, 2980519, 5352999, 204990870974, 203847186522, 0⟩, ⟨1, 207, 1, 5353000, 6093272, 88838193650, 88745251186, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1373022, 306366690, 114703302, 80603311488)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1373022, 306366690, 114703302, 80603311488)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_115_60, tailRank_115_60)
  | 1 => (baseRank_61_32, tailRank_61_32)
  | _ => (baseRank_115_60, tailRank_115_60)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 2)
  | 0, _ => rank_eq_115_60.symm
  | 1, _ => rank_eq_61_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1041999, 217062593, 77761528, 53564396611)
  | 1 => (185008, 22720272, 7328896, 3341691872)
  | _ => (1041999, 217062593, 77761528, 53564396611)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 14) (b.u - 2)
  | 0, _ => groupStats_361_115_60.symm
  | 1, _ => groupStats_216_61_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 23 14 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 14 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 99567⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 99567⟩
private def bonds : List AQInterval := [⟨0, 333, 3, 3111590, 5498858, 148012280934, 146363020658, 0⟩, ⟨1, 200, 1, 5498859, 6093272, 68796605243, 68710751611, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1373022, 306366690, 114703302, 80603311488)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1373022, 306366690, 114703302, 80603311488)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_115_60, tailRank_115_60)
  | 1 => (baseRank_61_32, tailRank_61_32)
  | _ => (baseRank_115_60, tailRank_115_60)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 2)
  | 0, _ => rank_eq_115_60.symm
  | 1, _ => rank_eq_61_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1038577, 215827251, 77499745, 53118438149)
  | 1 => (184016, 22506000, 7288720, 3295409120)
  | _ => (1038577, 215827251, 77499745, 53118438149)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 14) (b.u - 2)
  | 0, _ => groupStats_360_115_60.symm
  | 1, _ => groupStats_215_61_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 24 14 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 14 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 9212⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 9212⟩
private def bonds : List AQInterval := [⟨0, 329, 3, 3242661, 5639697, 78218108836, 77142323000, 0⟩, ⟨1, 201, 1, 5639698, 6093272, 62447805243, 62362739259, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1373022, 306366690, 114703302, 80603311488)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1373022, 306366690, 114703302, 80603311488)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_115_60, tailRank_115_60)
  | 1 => (baseRank_61_32, tailRank_61_32)
  | _ => (baseRank_115_60, tailRank_115_60)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 2)
  | 0, _ => rank_eq_115_60.symm
  | 1, _ => rank_eq_61_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1035155, 214595331, 77237962, 52674946949)
  | 1 => (183024, 22292720, 7248544, 3249553920)
  | _ => (1035155, 214595331, 77237962, 52674946949)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 14) (b.u - 2)
  | 0, _ => groupStats_359_115_60.symm
  | 1, _ => groupStats_214_61_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 25 14 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 14 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p25

namespace p26
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 13563⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 13563⟩
private def bonds : List AQInterval := [⟨0, 331, 3, 3373732, 5761740, 33033080934, 31394688930, 0⟩, ⟨1, 202, 1, 5761741, 6093272, 56099005243, 56014726907, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1373022, 306366690, 114703302, 80603311488)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1373022, 306366690, 114703302, 80603311488)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_115_60, tailRank_115_60)
  | 1 => (baseRank_61_32, tailRank_61_32)
  | _ => (baseRank_115_60, tailRank_115_60)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 2)
  | 0, _ => rank_eq_115_60.symm
  | 1, _ => rank_eq_61_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1031733, 213366833, 76976179, 52233916167)
  | 1 => (182032, 22080432, 7208368, 3204124288)
  | _ => (1031733, 213366833, 76976179, 52233916167)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 26) (b.w - 14) (b.u - 2)
  | 0, _ => groupStats_358_115_60.symm
  | 1, _ => groupStats_213_61_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 26 14 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 26 14 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p26

namespace p27
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 20077⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 20077⟩
private def bonds : List AQInterval := [⟨0, 340, 3, 3504803, 5853021, 0, 0, 0⟩, ⟨1, 202, 1, 5853022, 6093272, 56099005243, 56014726907, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1373022, 306366690, 114703302, 80603311488)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1373022, 306366690, 114703302, 80603311488)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_115_60, tailRank_115_60)
  | 1 => (baseRank_61_32, tailRank_61_32)
  | _ => (baseRank_115_60, tailRank_115_60)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 2)
  | 0, _ => rank_eq_115_60.symm
  | 1, _ => rank_eq_61_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1028311, 212141757, 76714396, 51795338959)
  | 1 => (181040, 21869136, 7168192, 3159118240)
  | _ => (1028311, 212141757, 76714396, 51795338959)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 27) (b.w - 14) (b.u - 2)
  | 0, _ => groupStats_357_115_60.symm
  | 1, _ => groupStats_212_61_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 27 14 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 27 14 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p27

namespace p28
private def book : Nat → BankSpec
  | 0 => ⟨191, 55, 25, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨191, 55, 25, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 162, 1, 3635874, 5881555, 0, 0, 0⟩, ⟨1, 202, 1, 5881556, 6093272, 56099005243, 56014726907, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.TailLow7040.baseRank_55_25, Koala7000.Anchor25QCert.TailLow7040.tailRank_55_25)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.TailLow7040.baseRank_55_25, Koala7000.Anchor25QCert.TailLow7040.tailRank_55_25)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.TailLow7040.rank_eq_55_25.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (132587, 14430221, 4712500, 1878510751)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (132587, 14430221, 4712500, 1878510751)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.TailLow7040.groupStats_191_55_25.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_41_23, tailRank_41_23)
  | 1 => (baseRank_61_32, tailRank_61_32)
  | _ => (baseRank_41_23, tailRank_41_23)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 2)
  | 0, _ => rank_eq_41_23.symm
  | 1, _ => rank_eq_61_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (66297, 6064982, 1765533, 671143088)
  | 1 => (180048, 21658832, 7128016, 3114533792)
  | _ => (66297, 6064982, 1765533, 671143088)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 28) (b.w - 14) (b.u - 2)
  | 0, _ => groupStats_163_41_23.symm
  | 1, _ => groupStats_211_61_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 28 14 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 28 14 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p28

namespace p29
private def book : Nat → BankSpec
  | 0 => ⟨334, 99, 47, 4100000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨334, 99, 47, 4100000, 1500⟩
private def bonds : List AQInterval := [⟨0, 286, 2, 3766945, 5810988, 55023192185, 54441172461, 0⟩, ⟨1, 204, 1, 5810989, 6093272, 59455802324, 59369948692, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_99_47, Koala7000.Anchor25QCert.HighRoute7040.tailRank_99_47)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_99_47, Koala7000.Anchor25QCert.HighRoute7040.tailRank_99_47)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_99_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (726312, 138728560, 46677192, 31585420808)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (726312, 138728560, 46677192, 31585420808)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_334_99_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_85_45, tailRank_85_45)
  | 1 => (baseRank_61_32, tailRank_61_32)
  | _ => (baseRank_85_45, tailRank_85_45)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 2)
  | 0, _ => rank_eq_85_45.symm
  | 1, _ => rank_eq_61_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (498542, 86323446, 27571170, 17909997424)
  | 1 => (179056, 21449520, 7087840, 3070368960)
  | _ => (498542, 86323446, 27571170, 17909997424)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 29) (b.w - 14) (b.u - 2)
  | 0, _ => groupStats_305_85_45.symm
  | 1, _ => groupStats_210_61_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 29 14 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 29 14 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p29

namespace p30
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 275, 2, 3898016, 6093272, 52318319342, 51784968148, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_86_45, tailRank_86_45)
  | _ => (baseRank_86_45, tailRank_86_45)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 2)
  | 0, _ => rank_eq_86_45.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (451088, 71410812, 25164546, 13418142540)
  | _ => (451088, 71410812, 25164546, 13418142540)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 30) (b.w - 14) (b.u - 2)
  | 0, _ => groupStats_275_86_45.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 30 14 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 30 14 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p30

namespace p31
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 277, 2, 4029087, 6093272, 47987579155, 47454765243, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_86_45, tailRank_86_45)
  | _ => (baseRank_86_45, tailRank_86_45)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 2)
  | 0, _ => rank_eq_86_45.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (449152, 70878412, 25053864, 13271732540)
  | _ => (449152, 70878412, 25053864, 13271732540)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 31) (b.w - 14) (b.u - 2)
  | 0, _ => groupStats_274_86_45.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 31 14 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 31 14 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 279, 2, 4160158, 6093272, 39881778654, 39349970368, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_86_45, tailRank_86_45)
  | _ => (baseRank_86_45, tailRank_86_45)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 2)
  | 0, _ => rank_eq_86_45.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (447216, 70347948, 24943182, 13126385404)
  | _ => (447216, 70347948, 24943182, 13126385404)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 32) (b.w - 14) (b.u - 2)
  | 0, _ => groupStats_273_86_45.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 32 14 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 32 14 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p32

namespace p33
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 282, 2, 4291229, 6093272, 27909362718, 27379039760, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_86_45, tailRank_86_45)
  | _ => (baseRank_86_45, tailRank_86_45)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 2)
  | 0, _ => rank_eq_86_45.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (445280, 69819420, 24832500, 12982097260)
  | _ => (445280, 69819420, 24832500, 12982097260)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 33) (b.w - 14) (b.u - 2)
  | 0, _ => groupStats_272_86_45.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 33 14 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 33 14 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p33

namespace p34
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 285, 2, 4422300, 6093272, 9368272896, 8840250192, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_86_45, tailRank_86_45)
  | _ => (baseRank_86_45, tailRank_86_45)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 2)
  | 0, _ => rank_eq_86_45.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (443344, 69292828, 24721818, 12838864236)
  | _ => (443344, 69292828, 24721818, 12838864236)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 34) (b.w - 14) (b.u - 2)
  | 0, _ => groupStats_271_86_45.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 34 14 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 34 14 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p34

namespace p35
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 283, 2, 4553371, 6093272, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_86_45, tailRank_86_45)
  | _ => (baseRank_86_45, tailRank_86_45)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 2)
  | 0, _ => rank_eq_86_45.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (441408, 68768172, 24611136, 12696682460)
  | _ => (441408, 68768172, 24611136, 12696682460)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 35) (b.w - 14) (b.u - 2)
  | 0, _ => groupStats_270_86_45.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 35 14 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 35 14 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p35

namespace p36
private def book : Nat → BankSpec
  | 0 => ⟨346, 104, 50, 4100000, 2050⟩
  | 1 => ⟨239, 75, 34, 3200000, 881⟩
  | _ => ⟨346, 104, 50, 4100000, 2050⟩
private def bonds : List AQInterval := [⟨0, 315, 2, 4684442, 5776170, 130567420194, 130086394350, 0⟩, ⟨1, 201, 1, 5776171, 6093272, 54431806706, 54348316018, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_104_50, Koala7000.Anchor25QCert.HighRoute7040.tailRank_104_50)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_104_50, Koala7000.Anchor25QCert.HighRoute7040.tailRank_104_50)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_104_50.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (827475, 164010220, 55881465, 38701983760)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (827475, 164010220, 55881465, 38701983760)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_346_104_50.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_90_48, tailRank_90_48)
  | 1 => (baseRank_61_32, tailRank_61_32)
  | _ => (baseRank_90_48, tailRank_90_48)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 2)
  | 0, _ => rank_eq_90_48.symm
  | 1, _ => rank_eq_61_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (562856, 99533995, 32933700, 21019029435)
  | 1 => (172112, 20012112, 6806608, 2772797728)
  | _ => (562856, 99533995, 32933700, 21019029435)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 36) (b.w - 14) (b.u - 2)
  | 0, _ => groupStats_310_90_48.symm
  | 1, _ => groupStats_203_61_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 36 14 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 36 14 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p36

namespace p37
private def book : Nat → BankSpec
  | 0 => ⟨346, 104, 50, 4100000, 2050⟩
  | 1 => ⟨210, 71, 31, 3200000, 881⟩
  | _ => ⟨346, 104, 50, 4100000, 2050⟩
private def bonds : List AQInterval := [⟨0, 297, 2, 4815513, 5449770, 74959220079, 74523233091, 0⟩, ⟨1, 176, 1, 5449771, 6093272, 20579055051, 20518957191, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_104_50, Koala7000.Anchor25QCert.HighRoute7040.tailRank_104_50)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_31)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_104_50, Koala7000.Anchor25QCert.HighRoute7040.tailRank_104_50)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_104_50.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_31.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (827475, 164010220, 55881465, 38701983760)
  | 1 => (230256, 28116160, 10490000, 4050029200)
  | _ => (827475, 164010220, 55881465, 38701983760)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_346_104_50.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_210_71_31.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_90_48, tailRank_90_48)
  | 1 => (baseRank_57_29, tailRank_57_29)
  | _ => (baseRank_90_48, tailRank_90_48)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 2)
  | 0, _ => rank_eq_90_48.symm
  | 1, _ => rank_eq_57_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (560740, 98878035, 32807085, 20815681835)
  | 1 => (126585, 12690400, 4663055, 1504687910)
  | _ => (560740, 98878035, 32807085, 20815681835)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 37) (b.w - 14) (b.u - 2)
  | 0, _ => groupStats_309_90_48.symm
  | 1, _ => groupStats_173_57_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 37 14 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 37 14 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p37

namespace p38
private def book : Nat → BankSpec
  | 0 => ⟨377, 112, 54, 4100000, 2089⟩
  | 1 => ⟨217, 63, 28, 3200000, 2280⟩
  | _ => ⟨377, 112, 54, 4100000, 2089⟩
private def bonds : List AQInterval := [⟨0, 329, 2, 4946584, 5350931, 274719082061, 274129559293, 0⟩, ⟨1, 182, 1, 5350932, 6093272, 5932673154, 5881579254, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_112_54, tailRank_112_54)
  | 1 => (Koala7000.Anchor25QCert.TailLow7040.baseRank_63_28, Koala7000.Anchor25QCert.TailLow7040.tailRank_63_28)
  | _ => (baseRank_112_54, tailRank_112_54)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_112_54.symm
  | 1, _ => Koala7000.Anchor25QCert.TailLow7040.rank_eq_63_28.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1044890, 225339290, 76041240, 57906843280)
  | 1 => (194706, 24099348, 7916188, 3564468474)
  | _ => (1044890, 225339290, 76041240, 57906843280)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_377_112_54.symm
  | 1, _ => Koala7000.Anchor25QCert.TailLow7040.groupStats_217_63_28.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_98_52, tailRank_98_52)
  | 1 => (baseRank_49_26, tailRank_49_26)
  | _ => (baseRank_98_52, tailRank_98_52)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 2)
  | 0, _ => rank_eq_98_52.symm
  | 1, _ => rank_eq_49_26.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (727500, 140614375, 46369925, 32463414375)
  | 1 => (101075, 10249200, 3214575, 1248406900)
  | _ => (727500, 140614375, 46369925, 32463414375)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 38) (b.w - 14) (b.u - 2)
  | 0, _ => groupStats_339_98_52.symm
  | 1, _ => groupStats_179_49_26.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 38 14 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 38 14 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p38

namespace p39
private def book : Nat → BankSpec
  | 0 => ⟨377, 112, 54, 4100000, 2089⟩
  | 1 => ⟨217, 63, 28, 3200000, 2280⟩
  | _ => ⟨377, 112, 54, 4100000, 2089⟩
private def bonds : List AQInterval := [⟨0, 331, 2, 5077655, 5327313, 243969082061, 243382536793, 0⟩, ⟨1, 187, 1, 5327314, 6093272, 10047867940, 9994193540, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_112_54, tailRank_112_54)
  | 1 => (Koala7000.Anchor25QCert.TailLow7040.baseRank_63_28, Koala7000.Anchor25QCert.TailLow7040.tailRank_63_28)
  | _ => (baseRank_112_54, tailRank_112_54)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_112_54.symm
  | 1, _ => Koala7000.Anchor25QCert.TailLow7040.rank_eq_63_28.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1044890, 225339290, 76041240, 57906843280)
  | 1 => (194706, 24099348, 7916188, 3564468474)
  | _ => (1044890, 225339290, 76041240, 57906843280)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_377_112_54.symm
  | 1, _ => Koala7000.Anchor25QCert.TailLow7040.groupStats_217_63_28.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_98_52, tailRank_98_52)
  | 1 => (baseRank_49_26, tailRank_49_26)
  | _ => (baseRank_98_52, tailRank_98_52)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 2)
  | 0, _ => rank_eq_98_52.symm
  | 1, _ => rank_eq_49_26.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (725000, 139766875, 46207000, 32176111875)
  | 1 => (100425, 10132850, 3193450, 1227580250)
  | _ => (725000, 139766875, 46207000, 32176111875)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 39) (b.w - 14) (b.u - 2)
  | 0, _ => groupStats_338_98_52.symm
  | 1, _ => groupStats_178_49_26.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 39 14 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 39 14 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p39

namespace p40
private def book : Nat → BankSpec
  | 0 => ⟨377, 112, 54, 4100000, 13546⟩
  | _ => ⟨377, 112, 54, 4100000, 13546⟩
private def bonds : List AQInterval := [⟨0, 327, 2, 5208726, 6093272, 188123020884, 187557295884, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_112_54, tailRank_112_54)
  | _ => (baseRank_112_54, tailRank_112_54)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_112_54.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1044890, 225339290, 76041240, 57906843280)
  | _ => (1044890, 225339290, 76041240, 57906843280)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_377_112_54.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_98_52, tailRank_98_52)
  | _ => (baseRank_98_52, tailRank_98_52)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 2)
  | 0, _ => rank_eq_98_52.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (722500, 138921875, 46044075, 31890501875)
  | _ => (722500, 138921875, 46044075, 31890501875)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 40) (b.w - 14) (b.u - 2)
  | 0, _ => groupStats_337_98_52.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 40 14 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 40 14 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p40

namespace p41
private def book : Nat → BankSpec
  | 0 => ⟨377, 112, 54, 4100000, 9148⟩
  | _ => ⟨377, 112, 54, 4100000, 9148⟩
private def bonds : List AQInterval := [⟨0, 327, 2, 5339797, 6093272, 188118920884, 187553196281, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_112_54, tailRank_112_54)
  | _ => (baseRank_112_54, tailRank_112_54)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_112_54.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1044890, 225339290, 76041240, 57906843280)
  | _ => (1044890, 225339290, 76041240, 57906843280)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_377_112_54.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_98_52, tailRank_98_52)
  | _ => (baseRank_98_52, tailRank_98_52)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 2)
  | 0, _ => rank_eq_98_52.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (720000, 138079375, 45881150, 31606579375)
  | _ => (720000, 138079375, 45881150, 31606579375)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 41) (b.w - 14) (b.u - 2)
  | 0, _ => groupStats_336_98_52.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 41 14 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 41 14 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p41

namespace p42
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 20080⟩
  | 1 => ⟨239, 75, 34, 3200000, 881⟩
  | _ => ⟨360, 122, 59, 4100000, 20080⟩
private def bonds : List AQInterval := [⟨0, 323, 2, 5470868, 6020826, 277330654316, 276690163894, 0⟩, ⟨1, 204, 1, 6020827, 6093272, 51420603782, 51336325843, 0⟩]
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
  | 0 => (baseRank_108_57, tailRank_108_57)
  | 1 => (baseRank_61_32, tailRank_61_32)
  | _ => (baseRank_108_57, tailRank_108_57)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 2)
  | 0, _ => rank_eq_108_57.symm
  | 1, _ => rank_eq_61_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (801625, 148339950, 56061225, 32342561900)
  | 1 => (166160, 18818736, 6565552, 2533508480)
  | _ => (801625, 148339950, 56061225, 32342561900)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 42) (b.w - 14) (b.u - 2)
  | 0, _ => groupStats_318_108_57.symm
  | 1, _ => groupStats_197_61_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 42 14 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 42 14 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p42

namespace p43
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 29889⟩
  | _ => ⟨360, 122, 59, 4100000, 29889⟩
private def bonds : List AQInterval := [⟨0, 321, 2, 5601939, 6093272, 217847884299, 217225056804, 0⟩]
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
  | 0 => (baseRank_108_57, tailRank_108_57)
  | _ => (baseRank_108_57, tailRank_108_57)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 2)
  | 0, _ => rank_eq_108_57.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (798600, 147378000, 55843920, 32036661800)
  | _ => (798600, 147378000, 55843920, 32036661800)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 43) (b.w - 14) (b.u - 2)
  | 0, _ => groupStats_317_108_57.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 43 14 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 43 14 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p43

namespace p44
private def book : Nat → BankSpec
  | 0 => ⟨217, 68, 31, 3200000, 2285⟩
  | _ => ⟨217, 68, 31, 3200000, 2285⟩
private def bonds : List AQInterval := [⟨0, 190, 1, 5733010, 6093272, 11753449270, 11692151279, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_31)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_31.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (223744, 27954928, 9821536, 4146890448)
  | _ => (223744, 27954928, 9821536, 4146890448)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_217_68_31.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_54_29, tailRank_54_29)
  | _ => (baseRank_54_29, tailRank_54_29)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 2)
  | 0, _ => rank_eq_54_29.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (115248, 11473644, 4028094, 1357291964)
  | _ => (115248, 11473644, 4028094, 1357291964)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 44) (b.w - 14) (b.u - 2)
  | 0, _ => groupStats_173_54_29.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 44 14 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 44 14 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p44

theorem choose (d : Nat) (hd : 14 - 2 ≤ d) (hdHi : d ≤ 44)
    (hLive : lamStartExact d 14 2901 3100 ≤ 6093272) (hReg : Regular d 14 2) : HasBook d 14 2 := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => omega
  | 8 => omega
  | 9 => omega
  | 10 => omega
  | 11 => omega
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
  | 42 => exact p42.offer
  | 43 => exact p43.offer
  | 44 => exact p44.offer
  | _ + 45 => omega

end R14H2

end Koala7000.Anchor25QCert.RegularHigh7040

end BundlePiece5
