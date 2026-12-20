import ProximityPrize.SubmissionLower.FirstRated7040RegularHighBundle005
import ProximityPrize.SubmissionLower.FirstRated7040HighRouteCacheBundle000
import ProximityPrize.SubmissionLower.FirstRated7040RegularHighCacheBundle002
import ProximityPrize.SubmissionLower.FirstRated7040RegularHighCacheBundle003
import ProximityPrize.SubmissionLower.FirstRated7040RegularHighCacheBundle006
import ProximityPrize.SubmissionLower.FirstRated7040RegularHighCacheBundle008
import ProximityPrize.SubmissionLower.FirstRated7040RegularHighCacheBundle009
import ProximityPrize.SubmissionLower.FirstRated7040RegularHighCacheBundle010
import ProximityPrize.SubmissionLower.FirstRated7040RegularHighCacheBundle011
import ProximityPrize.SubmissionLower.FirstRated7040RegularHighCore
import ProximityPrize.SubmissionLower.FirstRated7040RegularTailCacheBundle002
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle000
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle001
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle003
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle004
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle005
import ProximityPrize.SubmissionLower.FirstRated7040RegularHighCacheBundle000
import ProximityPrize.SubmissionLower.FirstRated7040TailLowCacheBundle000
import ProximityPrize.SubmissionLower.FirstRated7040RegularTailCacheBundle001

section BundlePiece0

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularHigh7040

namespace R6H1

namespace p5
private def book : Nat → BankSpec
  | 0 => ⟨377, 112, 54, 4100000, 13549⟩
  | 1 => ⟨239, 75, 34, 3200000, 225348⟩
  | 2 => ⟨239, 75, 34, 3200000, 225211⟩
  | _ => ⟨377, 112, 54, 4100000, 13549⟩
private def bonds : List AQInterval := [⟨0, 295, 8, 646049, 1356468, 159727640880, 156393603120, 0⟩, ⟨1, 210, 5, 1356469, 2253067, 0, 0, 0⟩, ⟨2, 217, 3, 2253068, 6093272, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_112_54, tailRank_112_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_112_54, tailRank_112_54)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_112_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1044890, 225339290, 76041240, 57906843280)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1044890, 225339290, 76041240, 57906843280)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_377_112_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_106_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_106_53)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_106_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_106_53)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_106_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (933120, 197579655, 64371150, 50024370015)
  | 1 => (252229, 33729496, 11286912, 5381897604)
  | 2 => (252229, 33729496, 11286912, 5381897604)
  | _ => (933120, 197579655, 64371150, 50024370015)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 5) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_372_106_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_234_69_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_234_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 5 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 5 6 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p5

namespace p6
private def book : Nat → BankSpec
  | 0 => ⟨377, 112, 54, 4100000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 67005⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨377, 112, 54, 4100000, 1500⟩
private def bonds : List AQInterval := [⟨0, 318, 8, 777120, 1025518, 52127240880, 48803621988, 0⟩, ⟨1, 198, 5, 1025519, 1729667, 24645418924, 24252874058, 0⟩, ⟨2, 195, 3, 1729668, 3256358, 101145459113, 100778379718, 0⟩, ⟨2, 248, 3, 3256359, 6093272, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_112_54, tailRank_112_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_112_54, tailRank_112_54)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_112_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1044890, 225339290, 76041240, 57906843280)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1044890, 225339290, 76041240, 57906843280)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_377_112_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_106_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_106_53)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_106_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_106_53)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_106_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (930204, 196494903, 64165563, 49620842271)
  | 1 => (250971, 33435124, 11229299, 5313014556)
  | 2 => (250971, 33435124, 11229299, 5313014556)
  | _ => (930204, 196494903, 64165563, 49620842271)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 6) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_371_106_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_233_69_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_233_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 6 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 6 6 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p6

namespace p7
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 225522⟩
  | 2 => ⟨239, 75, 34, 3200000, 225292⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 205, 5, 908191, 1004894, 30376568275, 29963204729, 0⟩, ⟨0, 207, 5, 1004895, 1679917, 31688111625, 31093295259, 0⟩, ⟨1, 210, 5, 1679918, 2683752, 0, 0, 0⟩, ⟨2, 220, 3, 2683753, 6093272, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 7 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 7 6 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p7

namespace p8
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 29934⟩
  | 1 => ⟨239, 75, 34, 3200000, 20083⟩
  | 2 => ⟨239, 75, 34, 3200000, 225310⟩
  | _ => ⟨239, 75, 34, 3200000, 29934⟩
private def bonds : List AQInterval := [⟨0, 206, 5, 1039262, 1830428, 7534511625, 6942691815, 0⟩, ⟨1, 215, 5, 1830429, 2857462, 0, 0, 0⟩, ⟨2, 222, 3, 2857463, 6093272, 0, 0, 0⟩]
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
  | 0 => (248455, 32850154, 11114073, 5177008402)
  | 1 => (248455, 32850154, 11114073, 5177008402)
  | 2 => (248455, 32850154, 11114073, 5177008402)
  | _ => (248455, 32850154, 11114073, 5177008402)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 8) (b.w - 6) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_231_69_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_231_69_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_231_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 8 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 8 6 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p8

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨377, 112, 54, 4100000, 99518⟩
  | 1 => ⟨239, 75, 34, 3200000, 225416⟩
  | 2 => ⟨239, 75, 34, 3200000, 225122⟩
  | _ => ⟨377, 112, 54, 4100000, 99518⟩
private def bonds : List AQInterval := [⟨0, 330, 7, 1170333, 1986856, 235406485770, 232479941514, 0⟩, ⟨1, 213, 4, 1986857, 3053389, 0, 0, 0⟩, ⟨2, 235, 3, 3053390, 6093272, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_112_54, tailRank_112_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_112_54, tailRank_112_54)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_112_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1044890, 225339290, 76041240, 57906843280)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1044890, 225339290, 76041240, 57906843280)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_377_112_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_106_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_106_53)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_106_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_106_53)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_106_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (921456, 193258143, 63548802, 48423235239)
  | 1 => (247197, 32559556, 11056460, 5109880264)
  | 2 => (247197, 32559556, 11056460, 5109880264)
  | _ => (921456, 193258143, 63548802, 48423235239)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_368_106_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_230_69_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_230_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 9 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 9 6 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 9204⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 9204⟩
private def bonds : List AQInterval := [⟨0, 344, 8, 1301404, 2034730, 153721615824, 149346366561, 0⟩, ⟨1, 221, 4, 2034731, 3021288, 11237588996, 10914226144, 0⟩, ⟨1, 205, 2, 3021289, 6093272, 0, 0, 0⟩]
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
  | 0 => (baseRank_123_61, tailRank_123_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | _ => (baseRank_123_61, tailRank_123_61)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => rank_eq_123_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1224531, 265370385, 97664973, 67935159033)
  | 1 => (245939, 32270216, 10998847, 5043332064)
  | _ => (1224531, 265370385, 97664973, 67935159033)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_374_123_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_229_69_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 10 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 6 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 1020⟩
  | 1 => ⟨384, 129, 62, 4200000, 44542⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨384, 129, 62, 4200000, 1020⟩
private def bonds : List AQInterval := [⟨0, 345, 8, 1432475, 1602445, 0, 0, 0⟩, ⟨1, 351, 8, 1602446, 2458096, 6074815824, 1713522699, 0⟩, ⟨2, 195, 2, 2458097, 4729728, 222860414877, 222679872378, 0⟩, ⟨2, 249, 3, 4729729, 6093272, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | 1 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1373022, 306366690, 114703302, 80603311488)
  | 1 => (1373022, 306366690, 114703302, 80603311488)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1373022, 306366690, 114703302, 80603311488)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_123_61, tailRank_123_61)
  | 1 => (baseRank_123_61, tailRank_123_61)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | _ => (baseRank_123_61, tailRank_123_61)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => rank_eq_123_61.symm
  | 1, _ => rank_eq_123_61.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1220625, 263909541, 97345332, 67388803377)
  | 1 => (1220625, 263909541, 97345332, 67388803377)
  | 2 => (244681, 31982134, 10941234, 4977361286)
  | _ => (1220625, 263909541, 97345332, 67388803377)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_373_123_61.symm
  | 1, _ => groupStats_373_123_61.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_228_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 11 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 6 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 284, 6, 1563546, 2224187, 1836018688, 255209549, 0⟩, ⟨1, 222, 4, 2224188, 3220196, 0, 0, 0⟩, ⟨1, 210, 2, 3220197, 6093272, 185753072146, 185493673132, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_94_46, Koala7000.Anchor25QCert.UpperLow7040.tailRank_94_46)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_94_46, Koala7000.Anchor25QCert.UpperLow7040.tailRank_94_46)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_94_46.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (568841, 96260794, 34662406, 19290370176)
  | 1 => (243423, 31695310, 10883621, 4911965414)
  | _ => (568841, 96260794, 34662406, 19290370176)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_293_94_46.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_227_69_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 12 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 6 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 13542⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 225436⟩
  | _ => ⟨360, 122, 59, 4100000, 13542⟩
private def bonds : List AQInterval := [⟨0, 332, 7, 1694617, 2557427, 48863936000, 45657795760, 0⟩, ⟨1, 215, 3, 2557428, 3965510, 82911406975, 82665689780, 0⟩, ⟨2, 234, 3, 3965511, 6093272, 0, 0, 0⟩]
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
  | 0 => (baseRank_116_58, tailRank_116_58)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | _ => (baseRank_116_58, tailRank_116_58)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => rank_eq_116_58.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1009490, 203412235, 75882850, 48354066255)
  | 1 => (242165, 31409744, 10826008, 4847141932)
  | 2 => (242165, 31409744, 10826008, 4847141932)
  | _ => (1009490, 203412235, 75882850, 48354066255)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_347_116_58.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_226_69_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_226_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 13 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 6 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨384, 129, 62, 4200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 358, 7, 1825688, 2077708, 187792199340, 185153985862, 0⟩, ⟨1, 222, 4, 2077709, 2912364, 12120783229, 11795021306, 0⟩, ⟨2, 201, 2, 2912365, 5284693, 186630014877, 186453967212, 0⟩, ⟨2, 254, 3, 5284694, 6093272, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1373022, 306366690, 114703302, 80603311488)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1373022, 306366690, 114703302, 80603311488)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_123_61, tailRank_123_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | _ => (baseRank_123_61, tailRank_123_61)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => rank_eq_123_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1208907, 259550445, 96386409, 65767211853)
  | 1 => (240907, 31125436, 10768395, 4782888324)
  | 2 => (240907, 31125436, 10768395, 4782888324)
  | _ => (1208907, 259550445, 96386409, 65767211853)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_370_123_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_225_69_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_225_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 14 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 6 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 13560⟩
  | 1 => ⟨239, 75, 34, 3200000, 225553⟩
  | 2 => ⟨239, 75, 34, 3200000, 225240⟩
  | _ => ⟨384, 129, 62, 4200000, 13560⟩
private def bonds : List AQInterval := [⟨0, 354, 7, 1956759, 2754694, 121177188846, 117350105670, 0⟩, ⟨1, 223, 4, 2754695, 4016053, 0, 0, 0⟩, ⟨2, 245, 3, 4016054, 6093272, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1373022, 306366690, 114703302, 80603311488)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1373022, 306366690, 114703302, 80603311488)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_123_61, tailRank_123_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | _ => (baseRank_123_61, tailRank_123_61)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => rank_eq_123_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1205001, 258105225, 96066768, 65232480453)
  | 1 => (239649, 30842386, 10710782, 4719202074)
  | 2 => (239649, 30842386, 10710782, 4719202074)
  | _ => (1205001, 258105225, 96066768, 65232480453)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_369_123_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_224_69_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_224_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 15 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 6 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 9210⟩
  | 1 => ⟨239, 75, 34, 3200000, 20098⟩
  | 2 => ⟨239, 75, 34, 3200000, 225286⟩
  | _ => ⟨384, 129, 62, 4200000, 9210⟩
private def bonds : List AQInterval := [⟨0, 360, 7, 2087830, 2922762, 0, 0, 0⟩, ⟨1, 220, 4, 2922763, 4217356, 0, 0, 0⟩, ⟨2, 246, 3, 4217357, 6093272, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1373022, 306366690, 114703302, 80603311488)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1373022, 306366690, 114703302, 80603311488)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_123_61, tailRank_123_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | _ => (baseRank_123_61, tailRank_123_61)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => rank_eq_123_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1201095, 256663911, 95747127, 64700635587)
  | 1 => (238391, 30560594, 10653169, 4656080666)
  | 2 => (238391, 30560594, 10653169, 4656080666)
  | _ => (1201095, 256663911, 95747127, 64700635587)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_368_123_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_223_69_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_223_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 16 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 16 6 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨360, 122, 59, 4100000, 1500⟩
private def bonds : List AQInterval := [⟨0, 341, 6, 2218901, 2859569, 168878373894, 166985756985, 0⟩, ⟨1, 218, 3, 2859570, 4068725, 66745006975, 66501295424, 0⟩, ⟨1, 215, 2, 4068726, 6093272, 119596409025, 119426354472, 0⟩]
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
  | 0 => (baseRank_116_58, tailRank_116_58)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | _ => (baseRank_116_58, tailRank_116_58)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => rank_eq_116_58.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (995566, 198601493, 74808342, 46691937489)
  | 1 => (237133, 30280060, 10595556, 4593521584)
  | _ => (995566, 198601493, 74808342, 46691937489)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_343_116_58.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_222_69_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 17 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 6 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 44582⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 225326⟩
  | _ => ⟨360, 122, 59, 4100000, 44582⟩
private def bonds : List AQInterval := [⟨0, 340, 6, 2349972, 3204576, 31651530400, 29834333963, 0⟩, ⟨1, 223, 3, 3204577, 4580154, 5028928450, 4673773513, 0⟩, ⟨2, 250, 3, 4580155, 6093272, 0, 0, 0⟩]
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
  | 0 => (baseRank_116_58, tailRank_116_58)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | _ => (baseRank_116_58, tailRank_116_58)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => rank_eq_116_58.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (992085, 197407510, 74539715, 46282401320)
  | 1 => (235875, 30000784, 10537943, 4531522312)
  | 2 => (235875, 30000784, 10537943, 4531522312)
  | _ => (992085, 197407510, 74539715, 46282401320)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_342_116_58.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_221_69_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_221_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 18 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 18 6 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 44544⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 225272⟩
  | _ => ⟨384, 129, 62, 4200000, 44544⟩
private def bonds : List AQInterval := [⟨0, 362, 6, 2481043, 3166739, 283876629217, 281638194739, 0⟩, ⟨1, 224, 3, 3166740, 4471529, 34540206975, 34300490832, 0⟩, ⟨2, 251, 3, 4471530, 6093272, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1373022, 306366690, 114703302, 80603311488)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1373022, 306366690, 114703302, 80603311488)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_123_61, tailRank_123_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | _ => (baseRank_123_61, tailRank_123_61)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => rank_eq_123_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1189377, 252363405, 94788204, 63122342073)
  | 1 => (234617, 29722766, 10480330, 4470080334)
  | 2 => (234617, 29722766, 10480330, 4470080334)
  | _ => (1189377, 252363405, 94788204, 63122342073)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_365_123_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_220_69_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_220_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 19 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 19 6 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 1500⟩
  | 1 => ⟨384, 129, 62, 4200000, 29900⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨384, 129, 62, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 363, 6, 2612114, 2704399, 136263554592, 134088846951, 0⟩, ⟨1, 356, 6, 2704400, 3659613, 0, 0, 0⟩, ⟨2, 209, 2, 3659614, 5813367, 138322814877, 138152760324, 0⟩, ⟨2, 261, 3, 5813368, 6093272, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | 1 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1373022, 306366690, 114703302, 80603311488)
  | 1 => (1373022, 306366690, 114703302, 80603311488)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1373022, 306366690, 114703302, 80603311488)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_123_61, tailRank_123_61)
  | 1 => (baseRank_123_61, tailRank_123_61)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | _ => (baseRank_123_61, tailRank_123_61)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => rank_eq_123_61.symm
  | 1, _ => rank_eq_123_61.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1185471, 250937715, 94468563, 62601965223)
  | 1 => (1185471, 250937715, 94468563, 62601965223)
  | 2 => (233359, 29446006, 10422717, 4409193134)
  | _ => (1185471, 250937715, 94468563, 62601965223)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_364_123_61.symm
  | 1, _ => groupStats_364_123_61.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_219_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 20 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 6 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 99617⟩
  | 1 => ⟨239, 75, 34, 3200000, 225552⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨384, 129, 62, 4200000, 99617⟩
private def bonds : List AQInterval := [⟨0, 367, 6, 2743185, 3670215, 8121605071, 5979050063, 0⟩, ⟨1, 223, 3, 3670216, 5484008, 0, 0, 0⟩, ⟨2, 262, 3, 5484009, 6093272, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1373022, 306366690, 114703302, 80603311488)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1373022, 306366690, 114703302, 80603311488)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_123_61, tailRank_123_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | _ => (baseRank_123_61, tailRank_123_61)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => rank_eq_123_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1181565, 249515931, 94148922, 62084435847)
  | 1 => (232101, 29170504, 10365104, 4348858196)
  | 2 => (232101, 29170504, 10365104, 4348858196)
  | _ => (1181565, 249515931, 94148922, 62084435847)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_363_123_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_218_69_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_218_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 21 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 6 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 20085⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 225451⟩
  | _ => ⟨360, 122, 59, 4100000, 20085⟩
private def bonds : List AQInterval := [⟨0, 339, 5, 2874256, 3829990, 197718739039, 196206492197, 0⟩, ⟨1, 209, 2, 3829991, 5684748, 120866820744, 120701261025, 0⟩, ⟨2, 262, 3, 5684749, 6093272, 0, 0, 0⟩]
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
  | 0 => (baseRank_116_58, tailRank_116_58)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | _ => (baseRank_116_58, tailRank_116_58)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => rank_eq_116_58.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (978161, 192666388, 73465207, 44668031874)
  | 1 => (230843, 28896260, 10307491, 4289073004)
  | 2 => (230843, 28896260, 10307491, 4289073004)
  | _ => (978161, 192666388, 73465207, 44668031874)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_338_116_58.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_217_69_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_217_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 22 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 6 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | 1 => ⟨239, 75, 34, 3200000, 150644⟩
  | 2 => ⟨239, 75, 34, 3200000, 225690⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 205, 3, 3005327, 3571594, 9340326681, 9151260195, 0⟩, ⟨1, 188, 2, 3571595, 4801249, 99638070720, 99494985171, 0⟩, ⟨2, 208, 2, 4801250, 6093272, 31113253080, 30971665809, 0⟩]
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
  | 0 => (173538, 18940938, 7262060, 2433233400)
  | 1 => (229585, 28623274, 10249878, 4229835042)
  | 2 => (229585, 28623274, 10249878, 4229835042)
  | _ => (173538, 18940938, 7262060, 2433233400)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_187_65_30.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_216_69_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_216_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 23 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 6 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 29880⟩
  | 1 => ⟨239, 75, 34, 3200000, 225343⟩
  | 2 => ⟨239, 75, 34, 3200000, 225652⟩
  | _ => ⟨384, 129, 62, 4200000, 29880⟩
private def bonds : List AQInterval := [⟨0, 361, 5, 3136398, 4036777, 343799114749, 341985972476, 0⟩, ⟨1, 240, 3, 4036778, 5770461, 0, 0, 0⟩, ⟨2, 253, 3, 5770462, 6093272, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1373022, 306366690, 114703302, 80603311488)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1373022, 306366690, 114703302, 80603311488)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_123_61, tailRank_123_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | _ => (baseRank_123_61, tailRank_123_61)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => rank_eq_123_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1169847, 245274015, 93189999, 60548854443)
  | 1 => (228327, 28351546, 10192265, 4171141794)
  | 2 => (228327, 28351546, 10192265, 4171141794)
  | _ => (1169847, 245274015, 93189999, 60548854443)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_360_123_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_215_69_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_215_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 24 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 6 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 29895⟩
  | 1 => ⟨239, 75, 34, 3200000, 66982⟩
  | 2 => ⟨239, 75, 34, 3200000, 225707⟩
  | _ => ⟨384, 129, 62, 4200000, 29895⟩
private def bonds : List AQInterval := [⟨0, 359, 5, 3267469, 4212145, 187975063071, 186235533729, 0⟩, ⟨1, 244, 3, 4212146, 5999851, 0, 0, 0⟩, ⟨2, 254, 3, 5999852, 6093272, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1373022, 306366690, 114703302, 80603311488)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1373022, 306366690, 114703302, 80603311488)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_123_61, tailRank_123_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | _ => (baseRank_123_61, tailRank_123_61)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => rank_eq_123_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1165941, 243867855, 92870358, 60042636843)
  | 1 => (227069, 28081076, 10134652, 4112990744)
  | 2 => (227069, 28081076, 10134652, 4112990744)
  | _ => (1165941, 243867855, 92870358, 60042636843)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_359_123_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_214_69_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_214_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 25 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 6 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p25

namespace p26
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 66621⟩
  | 1 => ⟨239, 75, 34, 3200000, 225559⟩
  | 2 => ⟨239, 75, 34, 3200000, 150576⟩
  | _ => ⟨384, 129, 62, 4200000, 66621⟩
private def bonds : List AQInterval := [⟨0, 363, 5, 3398540, 4288845, 219567378149, 217791148539, 0⟩, ⟨1, 233, 3, 4288846, 6060560, 0, 0, 0⟩, ⟨2, 255, 3, 6060561, 6093272, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1373022, 306366690, 114703302, 80603311488)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1373022, 306366690, 114703302, 80603311488)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_123_61, tailRank_123_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | _ => (baseRank_123_61, tailRank_123_61)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => rank_eq_123_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1162035, 242465601, 92550717, 59539227657)
  | 1 => (225811, 27811864, 10077039, 4055379376)
  | 2 => (225811, 27811864, 10077039, 4055379376)
  | _ => (1162035, 242465601, 92550717, 59539227657)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 26) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_358_123_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_213_69_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_213_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 26 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 26 6 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p26

namespace p27
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 9092⟩
  | 1 => ⟨239, 75, 34, 3200000, 44792⟩
  | _ => ⟨239, 75, 34, 3200000, 9092⟩
private def bonds : List AQInterval := [⟨0, 233, 3, 3529611, 4727512, 7148193911, 6906689680, 0⟩, ⟨1, 244, 3, 4727513, 6093272, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (224553, 27543910, 10019426, 3998305174)
  | 1 => (224553, 27543910, 10019426, 3998305174)
  | _ => (224553, 27543910, 10019426, 3998305174)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 27) (b.w - 6) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_212_69_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_212_69_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 27 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 27 6 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p27

namespace p28
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 2914⟩
  | 1 => ⟨239, 75, 34, 3200000, 3842⟩
  | _ => ⟨239, 75, 34, 3200000, 2914⟩
private def bonds : List AQInterval := [⟨0, 235, 3, 3660682, 4762980, 0, 0, 0⟩, ⟨1, 234, 3, 4762981, 6093272, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (223295, 27277214, 9961813, 3941765622)
  | 1 => (223295, 27277214, 9961813, 3941765622)
  | _ => (223295, 27277214, 9961813, 3941765622)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 28) (b.w - 6) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_211_69_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_211_69_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 28 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 28 6 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p28

namespace p29
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 20111⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 20111⟩
private def bonds : List AQInterval := [⟨0, 367, 5, 3791753, 4535428, 0, 0, 0⟩, ⟨1, 223, 2, 4535429, 6093272, 88678003193, 88509469150, 0⟩]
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
  | 0 => (baseRank_123_61, tailRank_123_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | _ => (baseRank_123_61, tailRank_123_61)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => rank_eq_123_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1150317, 238282275, 91591794, 58045772463)
  | 1 => (222037, 27011776, 9904200, 3885758204)
  | _ => (1150317, 238282275, 91591794, 58045772463)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 29) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_355_123_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_210_69_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 29 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 29 6 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p29

namespace p30
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 1500⟩
  | 1 => ⟨384, 129, 62, 4200000, 149466⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 375, 5, 3922824, 4117582, 0, 0, 0⟩, ⟨1, 344, 4, 4117583, 5455255, 310884944160, 309562989343, 0⟩, ⟨2, 238, 2, 5455256, 6093272, 42322788735, 42154265808, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | 1 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1373022, 306366690, 114703302, 80603311488)
  | 1 => (1373022, 306366690, 114703302, 80603311488)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1373022, 306366690, 114703302, 80603311488)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_123_61, tailRank_123_61)
  | 1 => (baseRank_123_61, tailRank_123_61)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | _ => (baseRank_123_61, tailRank_123_61)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => rank_eq_123_61.symm
  | 1, _ => rank_eq_123_61.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1146411, 236895645, 91272153, 57553518813)
  | 1 => (1146411, 236895645, 91272153, 57553518813)
  | 2 => (220779, 26747596, 9846587, 3830280404)
  | _ => (1146411, 236895645, 91272153, 57553518813)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 30) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_354_123_61.symm
  | 1, _ => groupStats_354_123_61.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_209_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 30 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 30 6 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p30

namespace p31
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 2741⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨384, 129, 62, 4200000, 2741⟩
private def bonds : List AQInterval := [⟨0, 352, 4, 4053895, 5220259, 390327807210, 388943973988, 0⟩, ⟨1, 217, 2, 5220260, 6093272, 2889244260, 2747656989, 0⟩]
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
  | 0 => (baseRank_123_61, tailRank_123_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | _ => (baseRank_123_61, tailRank_123_61)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => rank_eq_123_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1142505, 235512921, 90952512, 57064034517)
  | 1 => (219521, 26484674, 9788974, 3775329706)
  | _ => (1142505, 235512921, 90952512, 57064034517)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 31) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_353_123_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_208_69_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 31 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 31 6 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 2995⟩
  | 1 => ⟨239, 75, 34, 3200000, 225727⟩
  | _ => ⟨305, 100, 47, 3200000, 2995⟩
private def bonds : List AQInterval := [⟨0, 284, 3, 4184966, 5333609, 148437124901, 147912494959, 0⟩, ⟨1, 212, 2, 5333610, 6093272, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_94_46, Koala7000.Anchor25QCert.UpperLow7040.tailRank_94_46)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_94_46, Koala7000.Anchor25QCert.UpperLow7040.tailRank_94_46)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_94_46.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (522781, 83202784, 31784126, 15586892846)
  | 1 => (218263, 26223010, 9731361, 3720903594)
  | _ => (522781, 83202784, 31784126, 15586892846)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 32) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_273_94_46.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_207_69_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 32 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 32 6 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p32

namespace p33
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 13532⟩
  | 1 => ⟨239, 75, 34, 3200000, 225798⟩
  | _ => ⟨305, 100, 47, 3200000, 13532⟩
private def bonds : List AQInterval := [⟨0, 280, 3, 4316037, 5664192, 87550779172, 87055248536, 0⟩, ⟨1, 212, 2, 5664193, 6093272, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_94_46, Koala7000.Anchor25QCert.UpperLow7040.tailRank_94_46)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_94_46, Koala7000.Anchor25QCert.UpperLow7040.tailRank_94_46)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_94_46.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (520478, 82574065, 31640212, 15415252559)
  | 1 => (217005, 25962604, 9673748, 3666999552)
  | _ => (520478, 82574065, 31640212, 15415252559)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 33) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_272_94_46.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_206_69_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 33 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 33 6 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p33

namespace p34
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 66692⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 66692⟩
private def bonds : List AQInterval := [⟨0, 355, 4, 4447108, 5667958, 176631892762, 175302223044, 0⟩, ⟨1, 241, 2, 5667959, 6093272, 32508385870, 32339943137, 0⟩]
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
  | 0 => (baseRank_123_61, tailRank_123_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | _ => (baseRank_123_61, tailRank_123_61)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => rank_eq_123_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1130787, 231388185, 89993589, 55612119633)
  | 1 => (215747, 25703456, 9616135, 3613615064)
  | _ => (1130787, 231388185, 89993589, 55612119633)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 34) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_350_123_61.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_205_69_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 34 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 34 6 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p34

namespace p35
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 99774⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 99774⟩
private def bonds : List AQInterval := [⟨0, 359, 4, 4578179, 5901274, 94605892762, 93283976454, 0⟩, ⟨1, 242, 2, 5901275, 6093272, 17733988735, 17568516356, 0⟩]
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
  | 0 => (baseRank_123_61, tailRank_123_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | _ => (baseRank_123_61, tailRank_123_61)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => rank_eq_123_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1126881, 230021085, 89673948, 55133634633)
  | 1 => (214489, 25445566, 9558522, 3560747614)
  | _ => (1126881, 230021085, 89673948, 55133634633)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 35) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_349_123_61.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_204_69_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 35 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 35 6 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p35

namespace p36
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 9231⟩
  | _ => ⟨384, 129, 62, 4200000, 9231⟩
private def bonds : List AQInterval := [⟨0, 355, 4, 4709250, 6093272, 0, 0, 0⟩]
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
  | 0 => (baseRank_123_61, tailRank_123_61)
  | _ => (baseRank_123_61, tailRank_123_61)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => rank_eq_123_61.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1122975, 228657891, 89354307, 54657879927)
  | _ => (1122975, 228657891, 89354307, 54657879927)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 36) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_348_123_61.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 36 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 36 6 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p36

namespace p37
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 20130⟩
  | _ => ⟨384, 129, 62, 4200000, 20130⟩
private def bonds : List AQInterval := [⟨0, 358, 4, 4840321, 6093272, 0, 0, 0⟩]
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
  | 0 => (baseRank_123_61, tailRank_123_61)
  | _ => (baseRank_123_61, tailRank_123_61)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => rank_eq_123_61.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1119069, 227298603, 89034666, 54184847703)
  | _ => (1119069, 227298603, 89034666, 54184847703)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 37) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_347_123_61.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 37 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 37 6 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p37

namespace p38
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 226, 2, 4971392, 6093272, 60783606106, 60619689173, 0⟩]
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
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_201_69_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 38 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 38 6 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p38

namespace p39
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 229, 2, 5102463, 6093272, 51170803193, 51006922387, 0⟩]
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
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_200_69_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 39 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 39 6 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p39

namespace p40
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 232, 2, 5233534, 6093272, 41532400286, 41368561165, 0⟩]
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
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_199_69_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 40 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 40 6 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p40

namespace p41
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 234, 2, 5364605, 6093272, 45842794494, 45676121190, 0⟩]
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
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_198_69_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 41 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 41 6 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p41

namespace p42
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 239, 2, 5495676, 5728942, 40572385870, 40402942697, 0⟩, ⟨0, 237, 2, 5728943, 6093272, 19791597386, 19629304183, 0⟩]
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
  | 0 => (205683, 23675560, 9155231, 3204941184)
  | _ => (205683, 23675560, 9155231, 3204941184)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 42) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_197_69_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 42 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 42 6 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p42

namespace p43
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 241, 2, 5626747, 6093272, 28495585870, 28327640975, 0⟩]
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
  | 0 => (204425, 23427734, 9097618, 3156119462)
  | _ => (204425, 23427734, 9097618, 3156119462)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 43) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_196_69_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 43 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 43 6 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p43

namespace p44
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 244, 2, 5757818, 6093272, 18620383015, 18452529827, 0⟩]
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
  | 0 => (203167, 23181166, 9040005, 3107792134)
  | _ => (203167, 23181166, 9040005, 3107792134)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 44) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_195_69_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 44 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 44 6 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p44

theorem choose (d : Nat) (hd : 6 - 1 ≤ d) (hdHi : d ≤ 44)
    (hLive : lamStartExact d 6 2901 3100 ≤ 6093272) (hReg : Regular d 6 1) : HasBook d 6 1 := by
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
  | 42 => exact p42.offer
  | 43 => exact p43.offer
  | 44 => exact p44.offer
  | _ + 45 => omega

end R6H1

end Koala7000.Anchor25QCert.RegularHigh7040

end BundlePiece0

section BundlePiece1

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularHigh7040

namespace R6H2

namespace p4
private def book : Nat → BankSpec
  | 0 => ⟨191, 55, 25, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 225025⟩
  | _ => ⟨191, 55, 25, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 158, 4, 514978, 1328609, 0, 0, 0⟩, ⟨1, 197, 4, 1328610, 2334775, 36639688275, 36162434615, 0⟩, ⟨2, 228, 3, 2334776, 6093272, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.TailLow7040.baseRank_55_25, Koala7000.Anchor25QCert.TailLow7040.tailRank_55_25)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.TailLow7040.baseRank_55_25, Koala7000.Anchor25QCert.TailLow7040.tailRank_55_25)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.TailLow7040.rank_eq_55_25.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (132587, 14430221, 4712500, 1878510751)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (132587, 14430221, 4712500, 1878510751)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.TailLow7040.groupStats_191_55_25.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_49_23, tailRank_49_23)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | _ => (baseRank_49_23, tailRank_49_23)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => rank_eq_49_23.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (105948, 11168820, 3367716, 1419144624)
  | 1 => (252681, 33916520, 11290125, 5434008778)
  | 2 => (252681, 33916520, 11290125, 5434008778)
  | _ => (105948, 11168820, 3367716, 1419144624)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 4) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_187_49_23.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_235_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_235_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 4 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 4 6 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p4

namespace p5
private def book : Nat → BankSpec
  | 0 => ⟨377, 112, 54, 4100000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 225378⟩
  | 2 => ⟨239, 75, 34, 3200000, 225588⟩
  | _ => ⟨377, 112, 54, 4100000, 1500⟩
private def bonds : List AQInterval := [⟨0, 312, 8, 646049, 1053381, 147919640880, 144586746480, 0⟩, ⟨1, 200, 5, 1053382, 1820865, 16101404361, 15704137974, 0⟩, ⟨2, 180, 2, 1820866, 6093272, 230620441320, 230449433967, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_112_54, tailRank_112_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_112_54, tailRank_112_54)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_112_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1044890, 225339290, 76041240, 57906843280)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1044890, 225339290, 76041240, 57906843280)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_377_112_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_106_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_106_52)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_106_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_106_52)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_106_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (932800, 197511655, 64337230, 50007189375)
  | 1 => (251427, 33621830, 11232782, 5364756628)
  | 2 => (251427, 33621830, 11232782, 5364756628)
  | _ => (932800, 197511655, 64337230, 50007189375)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 5) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_372_106_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_234_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_234_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 5 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 5 6 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p5

namespace p6
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 9094⟩
  | 2 => ⟨239, 75, 34, 3200000, 225084⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 200, 5, 777120, 930551, 40520111625, 39924199539, 0⟩, ⟨1, 197, 5, 930552, 1624354, 13893426226, 13505114174, 0⟩, ⟨0, 205, 4, 1624355, 2695229, 0, 0, 0⟩, ⟨2, 231, 3, 2695230, 6093272, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 6 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 6 6 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p6

namespace p7
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 29935⟩
  | 1 => ⟨239, 75, 34, 3200000, 150452⟩
  | 2 => ⟨239, 75, 34, 3200000, 225274⟩
  | _ => ⟨239, 75, 34, 3200000, 29935⟩
private def bonds : List AQInterval := [⟨0, 202, 5, 908191, 1679276, 16443311625, 15850386567, 0⟩, ⟨1, 210, 5, 1679277, 2687770, 0, 0, 0⟩, ⟨2, 221, 3, 2687771, 6093272, 0, 0, 0⟩]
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
  | 0 => (248919, 33036212, 11118096, 5228014198)
  | 1 => (248919, 33036212, 11118096, 5228014198)
  | 2 => (248919, 33036212, 11118096, 5228014198)
  | _ => (248919, 33036212, 11118096, 5228014198)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 7) (b.w - 6) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_232_69_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_232_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_232_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 7 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 7 6 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p7

namespace p8
private def book : Nat → BankSpec
  | 0 => ⟨377, 112, 54, 4100000, 66501⟩
  | 1 => ⟨239, 75, 34, 3200000, 225402⟩
  | 2 => ⟨239, 75, 34, 3200000, 225102⟩
  | _ => ⟨377, 112, 54, 4100000, 66501⟩
private def bonds : List AQInterval := [⟨0, 326, 7, 1039262, 1864906, 320653685770, 317718887090, 0⟩, ⟨1, 211, 4, 1864907, 2931822, 14453623902, 14143719747, 0⟩, ⟨2, 234, 3, 2931823, 6093272, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_112_54, tailRank_112_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_112_54, tailRank_112_54)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_112_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1044890, 225339290, 76041240, 57906843280)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1044890, 225339290, 76041240, 57906843280)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_377_112_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_106_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_106_52)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_106_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_106_52)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_106_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (924055, 194267260, 63720787, 48803513000)
  | 1 => (247665, 32745284, 11060753, 5160518902)
  | 2 => (247665, 32745284, 11060753, 5160518902)
  | _ => (924055, 194267260, 63720787, 48803513000)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 8) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_369_106_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_231_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_231_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 8 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 8 6 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p8

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨377, 112, 54, 4100000, 99509⟩
  | 1 => ⟨239, 75, 34, 3200000, 225402⟩
  | 2 => ⟨239, 75, 34, 3200000, 225118⟩
  | _ => ⟨377, 112, 54, 4100000, 99509⟩
private def bonds : List AQInterval := [⟨0, 331, 7, 1170333, 2000790, 225041685770, 222116145130, 0⟩, ⟨1, 214, 4, 2000791, 3099829, 0, 0, 0⟩, ⟨2, 236, 3, 3099830, 6093272, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_112_54, tailRank_112_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_112_54, tailRank_112_54)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_112_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1044890, 225339290, 76041240, 57906843280)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1044890, 225339290, 76041240, 57906843280)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_377_112_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_106_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_106_52)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_106_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_106_52)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_106_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (921140, 193191625, 63515306, 48406603685)
  | 1 => (246411, 32455610, 11003410, 5093604208)
  | 2 => (246411, 32455610, 11003410, 5093604208)
  | _ => (921140, 193191625, 63515306, 48406603685)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_368_106_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_230_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_230_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 9 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 9 6 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 225585⟩
  | _ => ⟨384, 129, 62, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 343, 8, 1301404, 1728438, 130021015824, 125648006832, 0⟩, ⟨1, 211, 4, 1728439, 2611115, 40015200579, 39692865957, 0⟩, ⟨2, 189, 2, 2611116, 6093272, 185097238380, 184930711569, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1373022, 306366690, 114703302, 80603311488)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1373022, 306366690, 114703302, 80603311488)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_123_60, tailRank_123_60)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | _ => (baseRank_123_60, tailRank_123_60)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => rank_eq_123_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1223904, 265233856, 97588166, 67900294624)
  | 1 => (245157, 32167190, 10946067, 5027267608)
  | 2 => (245157, 32167190, 10946067, 5027267608)
  | _ => (1223904, 265233856, 97588166, 67900294624)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_374_123_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_229_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_229_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 10 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 6 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 278, 6, 1432475, 2100752, 31709243891, 30611134348, 0⟩, ⟨1, 218, 4, 2100753, 3082649, 0, 0, 0⟩, ⟨1, 209, 2, 3082650, 6093272, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_94_45, Koala7000.Anchor25QCert.UpperLow7040.tailRank_94_45)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_94_45, Koala7000.Anchor25QCert.UpperLow7040.tailRank_94_45)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_94_45.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (570400, 96811025, 34737130, 19463990925)
  | 1 => (243903, 31880024, 10888724, 4961506594)
  | _ => (570400, 96811025, 34737130, 19463990925)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_294_94_45.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_228_69_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 11 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 6 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨377, 122, 59, 4100000, 29840⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 225402⟩
  | _ => ⟨377, 122, 59, 4100000, 29840⟩
private def bonds : List AQInterval := [⟨0, 345, 7, 1563546, 2429154, 220407479040, 217003315200, 0⟩, ⟨1, 212, 3, 2429155, 3801729, 92665006975, 92418079724, 0⟩, ⟨2, 233, 3, 3801730, 6093272, 0, 0, 0⟩]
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
  | 0 => (1217280, 265353280, 96292930, 68426512960)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1217280, 265353280, 96292930, 68426512960)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_377_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_116_57, tailRank_116_57)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | _ => (baseRank_116_57, tailRank_116_57)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => rank_eq_116_57.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1071840, 225684670, 80682408, 56302886650)
  | 1 => (242649, 31594112, 10831381, 4896318658)
  | 2 => (242649, 31594112, 10831381, 4896318658)
  | _ => (1071840, 225684670, 80682408, 56302886650)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_365_116_57.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_227_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_227_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 12 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 6 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 13542⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 225436⟩
  | _ => ⟨360, 122, 59, 4100000, 13542⟩
private def bonds : List AQInterval := [⟨0, 332, 7, 1694617, 2557427, 39351936000, 36146716800, 0⟩, ⟨1, 215, 3, 2557428, 3965510, 76613806975, 76368871076, 0⟩, ⟨2, 234, 3, 3965511, 6093272, 0, 0, 0⟩]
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
  | 0 => (baseRank_116_57, tailRank_116_57)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | _ => (baseRank_116_57, tailRank_116_57)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => rank_eq_116_57.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1009200, 203353510, 75849210, 48340142050)
  | 1 => (241395, 31309454, 10774038, 4831701292)
  | 2 => (241395, 31309454, 10774038, 4831701292)
  | _ => (1009200, 203353510, 75849210, 48340142050)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_347_116_57.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_226_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_226_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 13 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 6 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 4377⟩
  | 1 => ⟨239, 75, 34, 3200000, 225557⟩
  | 2 => ⟨239, 75, 34, 3200000, 66944⟩
  | _ => ⟨384, 129, 62, 4200000, 4377⟩
private def bonds : List AQInterval := [⟨0, 351, 7, 1825688, 2585154, 135548603022, 132996189581, 0⟩, ⟨1, 219, 4, 2585155, 3810614, 0, 0, 0⟩, ⟨2, 244, 3, 3810615, 6093272, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1373022, 306366690, 114703302, 80603311488)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1373022, 306366690, 114703302, 80603311488)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_123_60, tailRank_123_60)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | _ => (baseRank_123_60, tailRank_123_60)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => rank_eq_123_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1208288, 259416896, 96310582, 65733457504)
  | 1 => (240141, 31026050, 10716695, 4767651988)
  | 2 => (240141, 31026050, 10716695, 4767651988)
  | _ => (1208288, 259416896, 96310582, 65733457504)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_370_123_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_225_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_225_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 14 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 6 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 29865⟩
  | 1 => ⟨239, 75, 34, 3200000, 100408⟩
  | 2 => ⟨239, 75, 34, 3200000, 225258⟩
  | _ => ⟨384, 129, 62, 4200000, 29865⟩
private def bonds : List AQInterval := [⟨0, 356, 7, 1956759, 2786462, 100445988846, 96620865262, 0⟩, ⟨1, 225, 4, 2786463, 4070437, 0, 0, 0⟩, ⟨2, 245, 3, 4070438, 6093272, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1373022, 306366690, 114703302, 80603311488)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1373022, 306366690, 114703302, 80603311488)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_123_60, tailRank_123_60)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | _ => (baseRank_123_60, tailRank_123_60)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => rank_eq_123_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1204384, 257972416, 95991186, 65198999904)
  | 1 => (238887, 30743900, 10659352, 4704168238)
  | 2 => (238887, 30743900, 10659352, 4704168238)
  | _ => (1204384, 257972416, 95991186, 65198999904)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_369_123_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_224_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_224_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 15 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 6 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨377, 112, 54, 4100000, 66560⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 225254⟩
  | _ => ⟨377, 112, 54, 4100000, 66560⟩
private def bonds : List AQInterval := [⟨0, 345, 6, 2087830, 2896655, 134656107540, 132938961852, 0⟩, ⟨1, 220, 3, 2896656, 4178934, 42457011349, 42218049506, 0⟩, ⟨2, 247, 3, 4178935, 6093272, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_112_54, tailRank_112_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_112_54, tailRank_112_54)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_112_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1044890, 225339290, 76041240, 57906843280)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1044890, 225339290, 76041240, 57906843280)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_377_112_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_106_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_106_52)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_106_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_106_52)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_106_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (900735, 185743800, 62076939, 45688065940)
  | 1 => (237633, 30463004, 10602009, 4641247534)
  | 2 => (237633, 30463004, 10602009, 4641247534)
  | _ => (900735, 185743800, 62076939, 45688065940)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_361_106_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_223_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_223_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 16 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 16 6 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 20082⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 225280⟩
  | _ => ⟨360, 122, 59, 4100000, 20082⟩
private def bonds : List AQInterval := [⟨0, 335, 6, 2218901, 3040017, 131494707891, 129658907637, 0⟩, ⟨1, 227, 3, 3040018, 4376974, 56943380955, 56690555475, 0⟩, ⟨2, 249, 3, 4376975, 6093272, 0, 0, 0⟩]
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
  | 0 => (baseRank_116_57, tailRank_116_57)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | _ => (baseRank_116_57, tailRank_116_57)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => rank_eq_116_57.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (995280, 198544150, 74775166, 46678490770)
  | 1 => (236379, 30183362, 10544666, 4578887368)
  | 2 => (236379, 30183362, 10544666, 4578887368)
  | _ => (995280, 198544150, 74775166, 46678490770)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_343_116_57.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_222_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_222_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 17 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 6 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 3088⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 225329⟩
  | _ => ⟨384, 129, 62, 4200000, 3088⟩
private def bonds : List AQInterval := [⟨0, 360, 6, 2349972, 3205067, 261788879216, 259572382164, 0⟩, ⟨1, 223, 3, 3205068, 4589059, 0, 0, 0⟩, ⟨2, 250, 3, 4589060, 6093272, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1373022, 306366690, 114703302, 80603311488)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1373022, 306366690, 114703302, 80603311488)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_123_60, tailRank_123_60)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | _ => (baseRank_123_60, tailRank_123_60)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => rank_eq_123_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1192672, 253662400, 95032998, 63612906208)
  | 1 => (235125, 29904974, 10487323, 4517085232)
  | 2 => (235125, 29904974, 10487323, 4517085232)
  | _ => (1192672, 253662400, 95032998, 63612906208)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_366_123_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_221_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_221_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 18 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 18 6 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 358, 6, 2481043, 2813062, 245807929419, 243612873543, 0⟩, ⟨1, 218, 3, 2813063, 3831366, 60367406975, 60124486645, 0⟩, ⟨1, 208, 2, 3831367, 6093272, 77311360177, 77065414713, 0⟩]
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
  | 0 => (baseRank_123_60, tailRank_123_60)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | _ => (baseRank_123_60, tailRank_123_60)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => rank_eq_123_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1188768, 252233536, 94713602, 63089941984)
  | 1 => (233871, 29627840, 10429980, 4455838618)
  | _ => (1188768, 252233536, 94713602, 63089941984)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_365_123_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_220_69_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 19 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 19 6 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 1500⟩
  | 1 => ⟨384, 129, 62, 4200000, 66595⟩
  | 2 => ⟨239, 75, 34, 3200000, 225571⟩
  | 3 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨384, 129, 62, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 363, 6, 2612114, 2661553, 124474154592, 122300561330, 0⟩, ⟨1, 362, 6, 2661554, 3488242, 117892779810, 115729820193, 0⟩, ⟨2, 219, 3, 3488243, 5239545, 0, 0, 0⟩, ⟨3, 261, 3, 5239546, 6093272, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | 1 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1373022, 306366690, 114703302, 80603311488)
  | 1 => (1373022, 306366690, 114703302, 80603311488)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1373022, 306366690, 114703302, 80603311488)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_123_60, tailRank_123_60)
  | 1 => (baseRank_123_60, tailRank_123_60)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | _ => (baseRank_123_60, tailRank_123_60)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => rank_eq_123_60.symm
  | 1, _ => rank_eq_123_60.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1184864, 250808576, 94394206, 62569831584)
  | 1 => (1184864, 250808576, 94394206, 62569831584)
  | 2 => (232617, 29351960, 10372637, 4395145018)
  | 3 => (232617, 29351960, 10372637, 4395145018)
  | _ => (1184864, 250808576, 94394206, 62569831584)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_364_123_60.symm
  | 1, _ => groupStats_364_123_60.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_219_69_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_219_69_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2901 3100 6093272 (384, 129, 62, 4200000) 20 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 6 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 99617⟩
  | 1 => ⟨239, 75, 34, 3200000, 225552⟩
  | 2 => ⟨239, 75, 34, 3200000, 100345⟩
  | _ => ⟨384, 129, 62, 4200000, 99617⟩
private def bonds : List AQInterval := [⟨0, 367, 6, 2743185, 3670215, 0, 0, 0⟩, ⟨1, 223, 3, 3670216, 5484008, 0, 0, 0⟩, ⟨2, 262, 3, 5484009, 6093272, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1373022, 306366690, 114703302, 80603311488)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1373022, 306366690, 114703302, 80603311488)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_123_60, tailRank_123_60)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | _ => (baseRank_123_60, tailRank_123_60)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => rank_eq_123_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1180960, 249387520, 94074810, 62052567200)
  | 1 => (231363, 29077334, 10315294, 4335001924)
  | 2 => (231363, 29077334, 10315294, 4335001924)
  | _ => (1180960, 249387520, 94074810, 62052567200)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_363_123_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_218_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_218_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 21 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 6 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 20085⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 100374⟩
  | _ => ⟨360, 122, 59, 4100000, 20085⟩
private def bonds : List AQInterval := [⟨0, 339, 5, 2874256, 3829990, 193229239039, 191717426912, 0⟩, ⟨1, 209, 2, 3829991, 5684748, 116623620744, 116458587447, 0⟩, ⟨2, 262, 3, 5684749, 6093272, 0, 0, 0⟩]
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
  | 0 => (baseRank_116_57, tailRank_116_57)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | _ => (baseRank_116_57, tailRank_116_57)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => rank_eq_116_57.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (977880, 192610750, 73432611, 44655166570)
  | 1 => (230109, 28803962, 10257951, 4275406828)
  | 2 => (230109, 28803962, 10257951, 4275406828)
  | _ => (977880, 192610750, 73432611, 44655166570)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_338_116_57.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_217_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_217_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 22 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 6 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 66651⟩
  | 1 => ⟨239, 75, 34, 3200000, 225364⟩
  | 2 => ⟨239, 75, 34, 3200000, 225538⟩
  | _ => ⟨360, 122, 59, 4100000, 66651⟩
private def bonds : List AQInterval := [⟨0, 342, 5, 3005327, 3802444, 211014982599, 209479041606, 0⟩, ⟨1, 235, 3, 3802445, 5417460, 0, 0, 0⟩, ⟨2, 253, 3, 5417461, 6093272, 0, 0, 0⟩]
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
  | 0 => (baseRank_116_57, tailRank_116_57)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | _ => (baseRank_116_57, tailRank_116_57)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => rank_eq_116_57.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (974400, 191434510, 73164100, 44257597450)
  | 1 => (228855, 28531844, 10200608, 4216357222)
  | 2 => (228855, 28531844, 10200608, 4216357222)
  | _ => (974400, 191434510, 73164100, 44257597450)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_337_116_57.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_216_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_216_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 23 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 6 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 29880⟩
  | 1 => ⟨239, 75, 34, 3200000, 150328⟩
  | 2 => ⟨239, 75, 34, 3200000, 225656⟩
  | _ => ⟨384, 129, 62, 4200000, 29880⟩
private def bonds : List AQInterval := [⟨0, 361, 5, 3136398, 4072450, 333971114749, 332158901456, 0⟩, ⟨1, 241, 3, 4072451, 5841631, 0, 0, 0⟩, ⟨2, 254, 3, 5841632, 6093272, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1373022, 306366690, 114703302, 80603311488)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1373022, 306366690, 114703302, 80603311488)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_123_60, tailRank_123_60)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | _ => (baseRank_123_60, tailRank_123_60)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => rank_eq_123_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1169248, 245147776, 93116622, 60517772064)
  | 1 => (227601, 28260980, 10143265, 4157850598)
  | 2 => (227601, 28260980, 10143265, 4157850598)
  | _ => (1169248, 245147776, 93116622, 60517772064)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_360_123_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_215_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_215_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 24 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 6 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 44582⟩
  | 1 => ⟨239, 75, 34, 3200000, 20066⟩
  | 2 => ⟨239, 75, 34, 3200000, 225688⟩
  | _ => ⟨384, 129, 62, 4200000, 44582⟩
private def bonds : List AQInterval := [⟨0, 360, 5, 3267469, 4211034, 186778041804, 185030182608, 0⟩, ⟨1, 244, 3, 4211035, 6001437, 0, 0, 0⟩, ⟨2, 255, 3, 6001438, 6093272, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1373022, 306366690, 114703302, 80603311488)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1373022, 306366690, 114703302, 80603311488)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_123_60, tailRank_123_60)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | _ => (baseRank_123_60, tailRank_123_60)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => rank_eq_123_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1165344, 243742336, 92797226, 60011813664)
  | 1 => (226347, 27991370, 10085922, 4099884448)
  | 2 => (226347, 27991370, 10085922, 4099884448)
  | _ => (1165344, 243742336, 92797226, 60011813664)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_359_123_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_214_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_214_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 25 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 6 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p25

namespace p26
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 225563⟩
  | 2 => ⟨239, 75, 34, 3200000, 225881⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 231, 3, 3398540, 4179530, 18773789579, 18529123243, 0⟩, ⟨1, 231, 3, 4179531, 5882220, 0, 0, 0⟩, ⟨2, 243, 3, 5882221, 6093272, 0, 0, 0⟩]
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
  | 0 => (225093, 27723014, 10028579, 4042456264)
  | 1 => (225093, 27723014, 10028579, 4042456264)
  | 2 => (225093, 27723014, 10028579, 4042456264)
  | _ => (225093, 27723014, 10028579, 4042456264)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 26) (b.w - 6) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_213_69_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_213_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_213_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 26 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 26 6 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p26

namespace p27
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 13481⟩
  | 1 => ⟨239, 75, 34, 3200000, 67068⟩
  | _ => ⟨239, 75, 34, 3200000, 13481⟩
private def bonds : List AQInterval := [⟨0, 233, 3, 3529611, 4696523, 952993911, 712258272, 0⟩, ⟨1, 237, 3, 4696524, 6093272, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (223839, 27455912, 9971236, 3985563538)
  | 1 => (223839, 27455912, 9971236, 3985563538)
  | _ => (223839, 27455912, 9971236, 3985563538)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 27) (b.w - 6) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_212_69_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_212_69_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 27 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 27 6 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p27

namespace p28
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 149263⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 149263⟩
private def bonds : List AQInterval := [⟨0, 370, 5, 3660682, 4705367, 0, 0, 0⟩, ⟨1, 228, 2, 4705368, 6093272, 80508394494, 80337420489, 0⟩]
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
  | 0 => (baseRank_123_60, tailRank_123_60)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | _ => (baseRank_123_60, tailRank_123_60)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => rank_eq_123_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1153632, 239549440, 91839038, 58510749088)
  | 1 => (222585, 27190064, 9913893, 3929203762)
  | _ => (1153632, 239549440, 91839038, 58510749088)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 28) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_356_123_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_211_69_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 28 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 28 6 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p28

namespace p29
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 99685⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 99685⟩
private def bonds : List AQInterval := [⟨0, 373, 5, 3791753, 4268632, 0, 0, 0⟩, ⟨1, 214, 2, 4268633, 5934855, 95161217809, 94997681996, 0⟩, ⟨1, 246, 2, 5934856, 6093272, 7817183015, 7650670099, 0⟩]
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
  | 0 => (baseRank_123_60, tailRank_123_60)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | _ => (baseRank_123_60, tailRank_123_60)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => rank_eq_123_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1149728, 238159616, 91519642, 58015971744)
  | 1 => (221331, 26925470, 9856550, 3873374428)
  | _ => (1149728, 238159616, 91519642, 58015971744)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 29) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_355_123_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_210_69_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 29 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 29 6 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p29

namespace p30
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 1500⟩
  | 1 => ⟨384, 129, 62, 4200000, 99776⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 376, 5, 3922824, 4049495, 0, 0, 0⟩, ⟨1, 347, 4, 4049496, 5191756, 333657292762, 332312780405, 0⟩, ⟨2, 232, 2, 5191757, 6093272, 56431594494, 56263607517, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | 1 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1373022, 306366690, 114703302, 80603311488)
  | 1 => (1373022, 306366690, 114703302, 80603311488)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1373022, 306366690, 114703302, 80603311488)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_123_60, tailRank_123_60)
  | 1 => (baseRank_123_60, tailRank_123_60)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | _ => (baseRank_123_60, tailRank_123_60)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => rank_eq_123_60.symm
  | 1, _ => rank_eq_123_60.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1145824, 236773696, 91200246, 57523970144)
  | 1 => (1145824, 236773696, 91200246, 57523970144)
  | 2 => (220077, 26662130, 9799207, 3818073028)
  | _ => (1145824, 236773696, 91200246, 57523970144)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 30) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_354_123_60.symm
  | 1, _ => groupStats_354_123_60.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_209_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 30 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 30 6 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p30

namespace p31
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | 1 => ⟨239, 75, 34, 3200000, 225638⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 194, 2, 4053895, 4920492, 48831701030, 48706951720, 0⟩, ⟨1, 212, 2, 4920493, 6093272, 20706847200, 20564216613, 0⟩]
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
  | 0 => (163725, 17209070, 6822365, 2121059780)
  | 1 => (218823, 26400044, 9741864, 3763297054)
  | _ => (163725, 17209070, 6822365, 2121059780)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 31) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_179_65_29.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_208_69_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 31 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 31 6 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 6236⟩
  | 1 => ⟨239, 75, 34, 3200000, 225732⟩
  | _ => ⟨305, 100, 47, 3200000, 6236⟩
private def bonds : List AQInterval := [⟨0, 282, 3, 4184966, 5443283, 134120340372, 133603628595, 0⟩, ⟨1, 213, 2, 5443284, 6093272, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_94_45, Koala7000.Anchor25QCert.UpperLow7040.tailRank_94_45)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_94_45, Koala7000.Anchor25QCert.UpperLow7040.tailRank_94_45)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_94_45.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (522100, 83093825, 31720795, 15566535125)
  | 1 => (217569, 26139212, 9684521, 3709043998)
  | _ => (522100, 83093825, 31720795, 15566535125)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 32) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_273_94_45.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_207_69_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 32 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 32 6 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p32

namespace p33
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 66676⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 66676⟩
private def bonds : List AQInterval := [⟨0, 355, 4, 4316037, 5336844, 169580092762, 168251089607, 0⟩, ⟨1, 234, 2, 5336845, 6093272, 44133994494, 43967533188, 0⟩]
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
  | 0 => (baseRank_123_60, tailRank_123_60)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | _ => (baseRank_123_60, tailRank_123_60)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => rank_eq_123_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1134112, 232639360, 90242058, 56064541728)
  | 1 => (216315, 25879634, 9627178, 3655311352)
  | _ => (1134112, 232639360, 90242058, 56064541728)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 33) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_351_123_60.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_206_69_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 33 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 33 6 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p33

namespace p34
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 66687⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 66687⟩
private def bonds : List AQInterval := [⟨0, 356, 4, 4447108, 5704451, 179286275637, 177949556390, 0⟩, ⟨1, 241, 2, 5704452, 6093272, 28188385870, 28020479087, 0⟩]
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
  | 0 => (baseRank_123_60, tailRank_123_60)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | _ => (baseRank_123_60, tailRank_123_60)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => rank_eq_123_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1130208, 231269056, 89922662, 55583565024)
  | 1 => (215061, 25621310, 9569835, 3602096608)
  | _ => (1130208, 231269056, 89922662, 55583565024)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 34) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_350_123_60.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_205_69_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 34 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 34 6 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p34

namespace p35
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 149392⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 149392⟩
private def bonds : List AQInterval := [⟨0, 360, 4, 4578179, 5929495, 97302275637, 95973305830, 0⟩, ⟨1, 242, 2, 5929496, 6093272, 0, 0, 0⟩]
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
  | 0 => (baseRank_123_60, tailRank_123_60)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | _ => (baseRank_123_60, tailRank_123_60)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => rank_eq_123_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1126304, 229902656, 89603266, 55105325024)
  | 1 => (213807, 25364240, 9512492, 3549397258)
  | _ => (1126304, 229902656, 89603266, 55105325024)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 35) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_349_123_60.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_204_69_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 35 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 35 6 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p35

namespace p36
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 6324⟩
  | _ => ⟨384, 129, 62, 4200000, 6324⟩
private def bonds : List AQInterval := [⟨0, 355, 4, 4709250, 6093272, 0, 0, 0⟩]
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
  | 0 => (baseRank_123_60, tailRank_123_60)
  | _ => (baseRank_123_60, tailRank_123_60)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => rank_eq_123_60.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1122400, 228540160, 89283870, 54629813920)
  | _ => (1122400, 228540160, 89283870, 54629813920)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 36) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_348_123_60.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 36 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 36 6 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p36

namespace p37
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 44650⟩
  | _ => ⟨384, 129, 62, 4200000, 44650⟩
private def bonds : List AQInterval := [⟨0, 359, 4, 4840321, 6093272, 0, 0, 0⟩]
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
  | 0 => (baseRank_123_60, tailRank_123_60)
  | _ => (baseRank_123_60, tailRank_123_60)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => rank_eq_123_60.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1118496, 227181568, 88964474, 54157023904)
  | _ => (1118496, 227181568, 88964474, 54157023904)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 37) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_347_123_60.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 37 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 37 6 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p37

namespace p38
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 227, 2, 4971392, 6093272, 59004403193, 58839550531, 0⟩]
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
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_201_69_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 38 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 38 6 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p38

namespace p39
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 230, 2, 5102463, 6093272, 49366000286, 49201189309, 0⟩]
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
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_200_69_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 39 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 39 6 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p39

namespace p40
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 232, 2, 5233534, 6093272, 37327600286, 37164282823, 0⟩]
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
  | 0 => (207537, 24097700, 9225777, 3293543638)
  | _ => (207537, 24097700, 9225777, 3293543638)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 40) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_199_69_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 40 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 40 6 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p40

namespace p41
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 237, 2, 5364605, 6091762, 48252385870, 48081989897, 0⟩, ⟨0, 238, 2, 6091763, 6093272, 0, 0, 0⟩]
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
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_198_69_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 41 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 41 6 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p41

namespace p42
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 67044⟩
  | 1 => ⟨239, 75, 34, 3200000, 225742⟩
  | _ => ⟨239, 75, 34, 3200000, 67044⟩
private def bonds : List AQInterval := [⟨0, 224, 2, 5495676, 5940730, 262029560, 114932326, 0⟩, ⟨1, 218, 2, 5940731, 6093272, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (205029, 23599862, 9111091, 3194722168)
  | 1 => (205029, 23599862, 9111091, 3194722168)
  | _ => (205029, 23599862, 9111091, 3194722168)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 42) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_197_69_32.symm
  | 1, _ => groupStats_197_69_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 42 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 42 6 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p42

namespace p43
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 242, 2, 5626747, 6093272, 26338783015, 26169972263, 0⟩]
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
  | 0 => (203775, 23352824, 9053748, 3146055682)
  | _ => (203775, 23352824, 9053748, 3146055682)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 43) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_196_69_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 43 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 43 6 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p43

namespace p44
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 243, 2, 5757818, 6093272, 12137185870, 11971270439, 0⟩]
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
  | 0 => (202521, 23107040, 8996405, 3097882018)
  | _ => (202521, 23107040, 8996405, 3097882018)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 44) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_195_69_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 44 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 44 6 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p44

theorem choose (d : Nat) (hd : 6 - 2 ≤ d) (hdHi : d ≤ 44)
    (hLive : lamStartExact d 6 2901 3100 ≤ 6093272) (hReg : Regular d 6 2) : HasBook d 6 2 := by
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
  | 42 => exact p42.offer
  | 43 => exact p43.offer
  | 44 => exact p44.offer
  | _ + 45 => omega

end R6H2

end Koala7000.Anchor25QCert.RegularHigh7040

end BundlePiece1

section BundlePiece2

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularHigh7040

namespace R6H3

namespace p3
private def book : Nat → BankSpec
  | 0 => ⟨191, 55, 25, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨191, 55, 25, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 153, 4, 383907, 1235642, 0, 0, 0⟩, ⟨1, 184, 3, 1235643, 2580266, 128654823939, 128284331664, 0⟩, ⟨1, 245, 3, 2580267, 6093272, 0, 0, 0⟩]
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
  | 0 => (baseRank_49_22, tailRank_49_22)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | _ => (baseRank_49_22, tailRank_49_22)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => rank_eq_49_22.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (105938, 11220734, 3357494, 1433135704)
  | 1 => (252720, 34048144, 11266688, 5477474912)
  | _ => (105938, 11220734, 3357494, 1433135704)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 3) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_188_49_22.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_236_69_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 3 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 3 6 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p3

namespace p4
private def book : Nat → BankSpec
  | 0 => ⟨377, 112, 54, 4100000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 225349⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨377, 112, 54, 4100000, 1500⟩
private def bonds : List AQInterval := [⟨0, 311, 8, 514978, 1144100, 212568827208, 209229672875, 0⟩, ⟨1, 204, 5, 1144101, 1952976, 0, 0, 0⟩, ⟨2, 197, 2, 1952977, 6093272, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_112_54, tailRank_112_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_112_54, tailRank_112_54)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_112_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1044890, 225339290, 76041240, 57906843280)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1044890, 225339290, 76041240, 57906843280)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_377_112_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_106_51, tailRank_106_51)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | _ => (baseRank_106_51, tailRank_106_51)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => rank_eq_106_51.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (934752, 198393832, 64441598, 50360791208)
  | 1 => (251472, 33753616, 11209744, 5407966304)
  | 2 => (251472, 33753616, 11209744, 5407966304)
  | _ => (934752, 198393832, 64441598, 50360791208)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 4) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_373_106_51.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_235_69_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_235_69_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 4 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 4 6 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p4

namespace p5
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 66999⟩
  | 2 => ⟨239, 75, 34, 3200000, 225404⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 195, 5, 646049, 877294, 41499311625, 40903278057, 0⟩, ⟨1, 195, 5, 877295, 1611181, 24683804361, 24285473220, 0⟩, ⟨0, 181, 2, 1611182, 4108714, 203375516381, 203113931082, 0⟩, ⟨2, 261, 4, 4108715, 6093272, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 5 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 5 6 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p5

namespace p6
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 20063⟩
  | 1 => ⟨239, 75, 34, 3200000, 225515⟩
  | 2 => ⟨239, 75, 34, 3200000, 225239⟩
  | _ => ⟨239, 75, 34, 3200000, 20063⟩
private def bonds : List AQInterval := [⟨0, 197, 5, 777120, 1524431, 17537711625, 16944650793, 0⟩, ⟨1, 206, 5, 1524432, 2518465, 0, 0, 0⟩, ⟨2, 220, 3, 2518466, 6093272, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 6 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 6 6 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p6

namespace p7
private def book : Nat → BankSpec
  | 0 => ⟨377, 112, 54, 4100000, 20047⟩
  | 1 => ⟨239, 75, 34, 3200000, 225419⟩
  | 2 => ⟨239, 75, 34, 3200000, 225282⟩
  | _ => ⟨377, 112, 54, 4100000, 20047⟩
private def bonds : List AQInterval := [⟨0, 321, 7, 908191, 1725542, 307265246429, 305189525974, 0⟩, ⟨1, 207, 4, 1725543, 2773503, 22469623902, 22158725262, 0⟩, ⟨2, 222, 3, 2773504, 6093272, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_112_54, tailRank_112_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_112_54, tailRank_112_54)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_112_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1044890, 225339290, 76041240, 57906843280)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1044890, 225339290, 76041240, 57906843280)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_377_112_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_106_51, tailRank_106_51)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | _ => (baseRank_106_51, tailRank_106_51)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => rank_eq_106_51.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (926016, 195144040, 63826100, 49151862760)
  | 1 => (247728, 32877520, 11038912, 5202957344)
  | 2 => (247728, 32877520, 11038912, 5202957344)
  | _ => (926016, 195144040, 63826100, 49151862760)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 7) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_370_106_51.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_232_69_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_232_69_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 7 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 7 6 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p7

namespace p8
private def book : Nat → BankSpec
  | 0 => ⟨377, 112, 54, 4100000, 66496⟩
  | 1 => ⟨239, 75, 34, 3200000, 225385⟩
  | 2 => ⟨239, 75, 34, 3200000, 150169⟩
  | _ => ⟨377, 112, 54, 4100000, 66496⟩
private def bonds : List AQInterval := [⟨0, 327, 7, 1039262, 1871484, 289460885770, 286529107466, 0⟩, ⟨1, 212, 4, 1871485, 2975800, 3759218055, 3448319415, 0⟩, ⟨2, 235, 3, 2975801, 6093272, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_112_54, tailRank_112_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_112_54, tailRank_112_54)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_112_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1044890, 225339290, 76041240, 57906843280)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1044890, 225339290, 76041240, 57906843280)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_377_112_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_106_51, tailRank_106_51)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | _ => (baseRank_106_51, tailRank_106_51)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => rank_eq_106_51.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (923104, 194066600, 63620934, 48753209960)
  | 1 => (246480, 32587984, 10981968, 5135784992)
  | 2 => (246480, 32587984, 10981968, 5135784992)
  | _ => (923104, 194066600, 63620934, 48753209960)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 8) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_369_106_51.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_231_69_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_231_69_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 8 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 8 6 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p8

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨377, 112, 54, 4100000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨377, 112, 54, 4100000, 1500⟩
private def bonds : List AQInterval := [⟨0, 327, 7, 1170333, 1802621, 132694401914, 129777803194, 0⟩, ⟨1, 214, 4, 1802622, 2774360, 6360806392, 6044954780, 0⟩, ⟨1, 204, 2, 2774361, 6093272, 0, 0, 0⟩]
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
  | 0 => (baseRank_106_51, tailRank_106_51)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | _ => (baseRank_106_51, tailRank_106_51)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => rank_eq_106_51.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (920192, 192992072, 63415768, 48356709128)
  | 1 => (245232, 32299696, 10925024, 5069190464)
  | _ => (920192, 192992072, 63415768, 48356709128)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_368_106_51.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_230_69_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 9 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 9 6 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 6307⟩
  | 1 => ⟨239, 75, 34, 3200000, 225403⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 6307⟩
private def bonds : List AQInterval := [⟨0, 343, 8, 1301404, 1913834, 82619815824, 78251287374, 0⟩, ⟨1, 212, 4, 1913835, 2855618, 3756018055, 3445119812, 0⟩, ⟨2, 208, 2, 2855619, 6093272, 179634790046, 179376150081, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1373022, 306366690, 114703302, 80603311488)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1373022, 306366690, 114703302, 80603311488)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_123_59, tailRank_123_59)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | _ => (baseRank_123_59, tailRank_123_59)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => rank_eq_123_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1222650, 264960800, 97435810, 67830566050)
  | 1 => (243984, 32012656, 10868080, 5003171264)
  | 2 => (243984, 32012656, 10868080, 5003171264)
  | _ => (1222650, 264960800, 97435810, 67830566050)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_374_123_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_229_69_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_229_69_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 10 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 6 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 225353⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 279, 6, 1432475, 2110866, 8981618688, 7399923048, 0⟩, ⟨1, 219, 4, 2110867, 3097709, 0, 0, 0⟩, ⟨2, 209, 2, 3097710, 6093272, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 11 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 6 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨377, 122, 59, 4100000, 9200⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 225417⟩
  | _ => ⟨377, 122, 59, 4100000, 9200⟩
private def bonds : List AQInterval := [⟨0, 334, 7, 1563546, 2440682, 190100279040, 186699049824, 0⟩, ⟨1, 213, 3, 2440683, 3845875, 85138602610, 84890876198, 0⟩, ⟨2, 233, 3, 3845876, 6093272, 0, 0, 0⟩]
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
  | 0 => (1217280, 265353280, 96292930, 68426512960)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1217280, 265353280, 96292930, 68426512960)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_377_122_59.symm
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
  | 0 => (1070916, 225489245, 80576150, 56254249715)
  | 1 => (241488, 31442320, 10754192, 4872848864)
  | 2 => (241488, 31442320, 10754192, 4872848864)
  | _ => (1070916, 225489245, 80576150, 56254249715)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_365_116_56.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_227_69_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_227_69_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 12 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 6 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 20068⟩
  | 1 => ⟨239, 75, 34, 3200000, 29945⟩
  | 2 => ⟨239, 75, 34, 3200000, 225385⟩
  | _ => ⟨360, 122, 59, 4100000, 20068⟩
private def bonds : List AQInterval := [⟨0, 335, 7, 1694617, 2433593, 10815936000, 7613479920, 0⟩, ⟨1, 227, 4, 2433594, 3629228, 0, 0, 0⟩, ⟨2, 231, 3, 3629229, 6093272, 0, 0, 0⟩]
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
  | 0 => (1008330, 203177336, 75749162, 48298369550)
  | 1 => (240240, 31159024, 10697248, 4808540672)
  | 2 => (240240, 31159024, 10697248, 4808540672)
  | _ => (1008330, 203177336, 75749162, 48298369550)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_347_116_56.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_226_69_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_226_69_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 13 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 6 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 20078⟩
  | 1 => ⟨239, 75, 34, 3200000, 100408⟩
  | 2 => ⟨239, 75, 34, 3200000, 225213⟩
  | _ => ⟨384, 129, 62, 4200000, 20078⟩
private def bonds : List AQInterval := [⟨0, 352, 7, 1825688, 2651510, 113175173738, 110613249368, 0⟩, ⟨1, 222, 4, 2651511, 3930648, 0, 0, 0⟩, ⟨2, 245, 3, 3930649, 6093272, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1373022, 306366690, 114703302, 80603311488)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1373022, 306366690, 114703302, 80603311488)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_123_59, tailRank_123_59)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | _ => (baseRank_123_59, tailRank_123_59)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => rank_eq_123_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1207050, 259149800, 96160170, 65665949050)
  | 1 => (238992, 30876976, 10640304, 4744797824)
  | 2 => (238992, 30876976, 10640304, 4744797824)
  | _ => (1207050, 259149800, 96160170, 65665949050)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_370_123_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_225_69_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_225_69_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 14 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 6 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 13560⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 225245⟩
  | _ => ⟨384, 129, 62, 4200000, 13560⟩
private def bonds : List AQInterval := [⟨0, 354, 7, 1956759, 2798059, 58983588846, 55162384446, 0⟩, ⟨1, 218, 3, 2798060, 4090932, 51183406975, 50941626035, 0⟩, ⟨2, 246, 3, 4090933, 6093272, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1373022, 306366690, 114703302, 80603311488)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1373022, 306366690, 114703302, 80603311488)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_123_59, tailRank_123_59)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | _ => (baseRank_123_59, tailRank_123_59)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => rank_eq_123_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1203150, 257706800, 95841260, 65132039050)
  | 1 => (237744, 30596176, 10583360, 4681617824)
  | 2 => (237744, 30596176, 10583360, 4681617824)
  | _ => (1203150, 257706800, 95841260, 65132039050)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_369_123_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_224_69_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_224_69_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 15 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 6 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 990⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨360, 122, 59, 4100000, 990⟩
private def bonds : List AQInterval := [⟨0, 336, 6, 2087830, 2454280, 251292451756, 249383065964, 0⟩, ⟨1, 205, 3, 2454281, 3394379, 68205339533, 67842346773, 0⟩, ⟨1, 174, 1, 3394380, 6093272, 265257425805, 265155361869, 0⟩]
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
  | 0 => (997899, 199568210, 74944664, 47049605000)
  | 1 => (236496, 30316624, 10526416, 4618998176)
  | _ => (997899, 199568210, 74944664, 47049605000)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_344_116_56.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_223_69_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 16 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 16 6 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 20082⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 225270⟩
  | _ => ⟨360, 122, 59, 4100000, 20082⟩
private def bonds : List AQInterval := [⟨0, 335, 6, 2218901, 3058210, 115135707891, 113301491667, 0⟩, ⟨1, 228, 3, 3058211, 4405007, 27279389579, 27033668017, 0⟩, ⟨2, 250, 3, 4405008, 6093272, 0, 0, 0⟩]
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
  | 0 => (994422, 198372122, 74676498, 46638150728)
  | 1 => (235248, 30038320, 10469472, 4556936384)
  | 2 => (235248, 30038320, 10469472, 4556936384)
  | _ => (994422, 198372122, 74676498, 46638150728)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_343_116_56.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_222_69_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_222_69_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 17 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 6 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 13554⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 225276⟩
  | _ => ⟨384, 129, 62, 4200000, 13554⟩
private def bonds : List AQInterval := [⟨0, 361, 6, 2349972, 3149938, 244333654190, 242108871748, 0⟩, ⟨1, 225, 3, 3149939, 4483646, 21186602610, 20946810243, 0⟩, ⟨2, 251, 3, 4483647, 6093272, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1373022, 306366690, 114703302, 80603311488)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1373022, 306366690, 114703302, 80603311488)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_123_59, tailRank_123_59)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | _ => (baseRank_123_59, tailRank_123_59)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => rank_eq_123_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1191450, 253401200, 94884530, 63547570450)
  | 1 => (234000, 29761264, 10412528, 4495429952)
  | 2 => (234000, 29761264, 10412528, 4495429952)
  | _ => (1191450, 253401200, 94884530, 63547570450)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_366_123_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_221_69_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_221_69_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 18 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 18 6 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 1500⟩
  | 1 => ⟨360, 122, 59, 4100000, 29903⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | 3 => ⟨239, 75, 34, 3200000, 225591⟩
  | _ => ⟨384, 129, 62, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 360, 6, 2481043, 2632905, 234782879216, 232568934874, 0⟩, ⟨1, 341, 6, 2632906, 3605573, 0, 0, 0⟩, ⟨2, 210, 2, 3605574, 5997415, 130038011949, 129867822813, 0⟩, ⟨3, 260, 3, 5997416, 6093272, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | 1 => (baseRank_122_59, tailRank_122_59)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | 1, _ => rank_eq_122_59.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1373022, 306366690, 114703302, 80603311488)
  | 1 => (1152000, 241264960, 90996920, 59536356160)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1373022, 306366690, 114703302, 80603311488)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | 1, _ => groupStats_360_122_59.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_123_59, tailRank_123_59)
  | 1 => (baseRank_116_56, tailRank_116_56)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | _ => (baseRank_123_59, tailRank_123_59)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => rank_eq_123_59.symm
  | 1, _ => rank_eq_116_56.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1187550, 251973800, 94565620, 63025142050)
  | 1 => (987468, 195990377, 74140166, 45822401327)
  | 2 => (232752, 29485456, 10355584, 4434476384)
  | 3 => (232752, 29485456, 10355584, 4434476384)
  | _ => (1187550, 251973800, 94565620, 63025142050)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_365_123_59.symm
  | 1, _ => groupStats_341_116_56.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_220_69_31.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_220_69_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2901 3100 6093272 (384, 129, 62, 4200000) 19 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 19 6 3 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 66585⟩
  | 1 => ⟨239, 75, 34, 3200000, 1715⟩
  | _ => ⟨384, 129, 62, 4200000, 66585⟩
private def bonds : List AQInterval := [⟨0, 362, 6, 2612114, 3666537, 94431579810, 92270837835, 0⟩, ⟨1, 204, 2, 3666538, 6093272, 76589508747, 76343652837, 0⟩]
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
  | 0 => (baseRank_123_59, tailRank_123_59)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | _ => (baseRank_123_59, tailRank_123_59)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => rank_eq_123_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1183650, 250550300, 94246710, 62505564550)
  | 1 => (231504, 29210896, 10298640, 4374073184)
  | _ => (1183650, 250550300, 94246710, 62505564550)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_364_123_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_219_69_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 20 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 6 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 99608⟩
  | 1 => ⟨239, 75, 34, 3200000, 225553⟩
  | 2 => ⟨239, 75, 34, 3200000, 225734⟩
  | _ => ⟨384, 129, 62, 4200000, 99608⟩
private def bonds : List AQInterval := [⟨0, 368, 6, 2743185, 3671694, 0, 0, 0⟩, ⟨1, 223, 3, 3671695, 5486999, 0, 0, 0⟩, ⟨2, 244, 3, 5487000, 6093272, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1373022, 306366690, 114703302, 80603311488)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1373022, 306366690, 114703302, 80603311488)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_123_59, tailRank_123_59)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | _ => (baseRank_123_59, tailRank_123_59)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => rank_eq_123_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1179750, 249130700, 93927800, 61988830150)
  | 1 => (230256, 28937584, 10241696, 4314217856)
  | 2 => (230256, 28937584, 10241696, 4314217856)
  | _ => (1179750, 249130700, 93927800, 61988830150)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_363_123_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_218_69_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_218_69_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 21 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 6 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 29888⟩
  | 1 => ⟨239, 75, 34, 3200000, 225541⟩
  | 2 => ⟨239, 75, 34, 3200000, 225788⟩
  | _ => ⟨360, 122, 59, 4100000, 29888⟩
private def bonds : List AQInterval := [⟨0, 339, 5, 2874256, 3812688, 179760739039, 178250231057, 0⟩, ⟨1, 226, 3, 3812689, 5653976, 0, 0, 0⟩, ⟨2, 244, 3, 5653977, 6093272, 0, 0, 0⟩]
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
  | 0 => (977037, 192443837, 73335668, 44616570773)
  | 1 => (229008, 28665520, 10184752, 4254907904)
  | 2 => (229008, 28665520, 10184752, 4254907904)
  | _ => (977037, 192443837, 73335668, 44616570773)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_338_116_56.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_217_69_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_217_69_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 22 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 6 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 66645⟩
  | 1 => ⟨239, 75, 34, 3200000, 225347⟩
  | 2 => ⟨239, 75, 34, 3200000, 225600⟩
  | _ => ⟨360, 122, 59, 4100000, 66645⟩
private def bonds : List AQInterval := [⟨0, 343, 5, 3005327, 3927320, 203659563860, 202116895702, 0⟩, ⟨1, 238, 3, 3927321, 5667012, 0, 0, 0⟩, ⟨2, 254, 3, 5667013, 6093272, 0, 0, 0⟩]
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
  | 0 => (973560, 191268611, 73067502, 44219344385)
  | 1 => (227760, 28394704, 10127808, 4196140832)
  | 2 => (227760, 28394704, 10127808, 4196140832)
  | _ => (973560, 191268611, 73067502, 44219344385)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_337_116_56.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_216_69_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_216_69_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 23 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 6 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 9217⟩
  | 1 => ⟨239, 75, 34, 3200000, 29943⟩
  | 2 => ⟨239, 75, 34, 3200000, 100461⟩
  | _ => ⟨384, 129, 62, 4200000, 9217⟩
private def bonds : List AQInterval := [⟨0, 356, 5, 3136398, 4088043, 274209420560, 272444863147, 0⟩, ⟨1, 242, 3, 4088044, 5875404, 0, 0, 0⟩, ⟨2, 255, 3, 5875405, 6093272, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1373022, 306366690, 114703302, 80603311488)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1373022, 306366690, 114703302, 80603311488)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_123_59, tailRank_123_59)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | _ => (baseRank_123_59, tailRank_123_59)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => rank_eq_123_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1168050, 244895300, 92971070, 60455607550)
  | 1 => (226512, 28125136, 10070864, 4137914144)
  | 2 => (226512, 28125136, 10070864, 4137914144)
  | _ => (1168050, 244895300, 92971070, 60455607550)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_360_123_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_215_69_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_215_69_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 24 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 6 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 225539⟩
  | 2 => ⟨239, 75, 34, 3200000, 225897⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 229, 3, 3267469, 4164173, 6229798255, 5990132531, 0⟩, ⟨1, 232, 3, 4164174, 5930855, 0, 0, 0⟩, ⟨2, 243, 3, 5930856, 6093272, 0, 0, 0⟩]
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
  | 0 => (225264, 27856816, 10013920, 4080225344)
  | 1 => (225264, 27856816, 10013920, 4080225344)
  | 2 => (225264, 27856816, 10013920, 4080225344)
  | _ => (225264, 27856816, 10013920, 4080225344)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 6) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_214_69_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_214_69_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_214_69_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 25 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 6 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p25

namespace p26
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 2913⟩
  | 1 => ⟨239, 75, 34, 3200000, 100437⟩
  | _ => ⟨239, 75, 34, 3200000, 2913⟩
private def bonds : List AQInterval := [⟨0, 232, 3, 3398540, 4574970, 9723906975, 9368169567, 0⟩, ⟨1, 236, 3, 4574971, 6093272, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 26 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 26 6 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p26

namespace p27
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 99674⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 99674⟩
private def bonds : List AQInterval := [⟨0, 367, 5, 3529611, 4659204, 84503799341, 82748749681, 0⟩, ⟨1, 228, 2, 4659205, 6093272, 74002794494, 73832627590, 0⟩]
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
  | 0 => (baseRank_123_59, tailRank_123_59)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | _ => (baseRank_123_59, tailRank_123_59)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => rank_eq_123_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1156350, 240695000, 92014340, 58947692050)
  | 1 => (222768, 27323920, 9900032, 3966451424)
  | _ => (1156350, 240695000, 92014340, 58947692050)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 27) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_357_123_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_212_69_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 27 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 27 6 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p27

namespace p28
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 66646⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 66646⟩
private def bonds : List AQInterval := [⟨0, 366, 5, 3660682, 4491401, 0, 0, 0⟩, ⟨1, 223, 2, 4491402, 6093272, 77945203193, 77778000688, 0⟩]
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
  | 0 => (baseRank_123_59, tailRank_123_59)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | _ => (baseRank_123_59, tailRank_123_59)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => rank_eq_123_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1152450, 239302700, 91695430, 58450640950)
  | 1 => (221520, 27059344, 9843088, 3910361312)
  | _ => (1152450, 239302700, 91695430, 58450640950)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 28) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_356_123_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_211_69_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 28 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 28 6 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p28

namespace p29
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 1500⟩
  | 1 => ⟨384, 129, 62, 4200000, 149474⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 373, 5, 3791753, 4012517, 0, 0, 0⟩, ⟨1, 341, 4, 4012518, 5335481, 259632395568, 258335694318, 0⟩, ⟨2, 238, 2, 5335482, 6093272, 48901983015, 48730373016, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | 1 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1373022, 306366690, 114703302, 80603311488)
  | 1 => (1373022, 306366690, 114703302, 80603311488)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1373022, 306366690, 114703302, 80603311488)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_123_59, tailRank_123_59)
  | 1 => (baseRank_123_59, tailRank_123_59)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | _ => (baseRank_123_59, tailRank_123_59)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => rank_eq_123_59.symm
  | 1, _ => rank_eq_123_59.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1148550, 237914300, 91376520, 57956370550)
  | 1 => (1148550, 237914300, 91376520, 57956370550)
  | 2 => (220272, 26796016, 9786144, 3854799104)
  | _ => (1148550, 237914300, 91376520, 57956370550)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 29) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_355_123_59.symm
  | 1, _ => groupStats_355_123_59.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_210_69_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 29 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 29 6 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p29

namespace p30
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 1500⟩
  | 1 => ⟨210, 71, 31, 3200000, 881⟩
  | 2 => ⟨239, 75, 34, 3200000, 225627⟩
  | _ => ⟨384, 129, 62, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 377, 5, 3922824, 3951818, 0, 0, 0⟩, ⟨1, 194, 2, 3951819, 4957361, 41865301030, 41741415989, 0⟩, ⟨2, 213, 2, 4957362, 6093272, 17778844260, 17635409748, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_31)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1373022, 306366690, 114703302, 80603311488)
  | 1 => (230256, 28116160, 10490000, 4050029200)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1373022, 306366690, 114703302, 80603311488)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_210_71_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_123_59, tailRank_123_59)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_28, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_28)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | _ => (baseRank_123_59, tailRank_123_59)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => rank_eq_123_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_28.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1144650, 236529800, 91057610, 57464873050)
  | 1 => (163647, 17282666, 6797020, 2141430644)
  | 2 => (219024, 26533936, 9729200, 3799762304)
  | _ => (1144650, 236529800, 91057610, 57464873050)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 30) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_354_123_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_180_65_28.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_209_69_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 30 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 30 6 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p30

namespace p31
private def book : Nat → BankSpec
  | 0 => ⟨223, 83, 38, 3200000, 2910⟩
  | 1 => ⟨239, 75, 34, 3200000, 225669⟩
  | _ => ⟨223, 83, 38, 3200000, 2910⟩
private def bonds : List AQInterval := [⟨0, 201, 2, 4053895, 5242250, 96457187971, 96281645687, 0⟩, ⟨1, 214, 2, 5242251, 6093272, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_83_38, Koala7000.Anchor25QCert.HighRoute7040.tailRank_83_38)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_83_38, Koala7000.Anchor25QCert.HighRoute7040.tailRank_83_38)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_83_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (327405, 43027595, 17461470, 6612745295)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (327405, 43027595, 17461470, 6612745295)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_223_83_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_77_35, tailRank_77_35)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | _ => (baseRank_77_35, tailRank_77_35)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => rank_eq_77_35.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (239166, 27361158, 11787384, 3637056444)
  | 1 => (217776, 26273104, 9672256, 3745248416)
  | _ => (239166, 27361158, 11787384, 3637056444)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 31) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_192_77_35.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_208_69_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 31 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 31 6 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 4293⟩
  | 1 => ⟨239, 75, 34, 3200000, 225736⟩
  | _ => ⟨305, 100, 47, 3200000, 4293⟩
private def bonds : List AQInterval := [⟨0, 280, 3, 4184966, 5552275, 116309155875, 115800808491, 0⟩, ⟨1, 214, 2, 5552276, 6093272, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_94_44, Koala7000.Anchor25QCert.UpperLow7040.tailRank_94_44)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_94_44, Koala7000.Anchor25QCert.UpperLow7040.tailRank_94_44)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_94_44.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (520965, 82912230, 31616385, 15532605900)
  | 1 => (216528, 26013520, 9615312, 3691254944)
  | _ => (520965, 82912230, 31616385, 15532605900)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 32) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_273_94_44.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_207_69_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 32 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 32 6 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p32

namespace p33
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 44628⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 44628⟩
private def bonds : List AQInterval := [⟨0, 353, 4, 4316037, 5505103, 135463527025, 134151351112, 0⟩, ⟨1, 235, 2, 5505104, 6093272, 23263597386, 23100873438, 0⟩]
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
  | 0 => (baseRank_123_59, tailRank_123_59)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | _ => (baseRank_123_59, tailRank_123_59)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => rank_eq_123_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1132950, 232399700, 90100880, 56006939950)
  | 1 => (215280, 25755184, 9558368, 3637779392)
  | _ => (1132950, 232399700, 90100880, 56006939950)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 33) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_351_123_59.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_206_69_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 33 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 33 6 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p33

namespace p34
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 99766⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 99766⟩
private def bonds : List AQInterval := [⟨0, 357, 4, 4447108, 5745827, 174540258518, 173197191638, 0⟩, ⟨1, 242, 2, 5745828, 6093272, 7301988735, 7137810576, 0⟩]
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
  | 0 => (baseRank_123_59, tailRank_123_59)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | _ => (baseRank_123_59, tailRank_123_59)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => rank_eq_123_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1129050, 231030800, 89781970, 55526456050)
  | 1 => (214032, 25498096, 9501424, 3584819264)
  | _ => (1129050, 231030800, 89781970, 55526456050)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 34) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_350_123_59.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_205_69_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 34 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 34 6 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p34

namespace p35
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 4386⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 4386⟩
private def bonds : List AQInterval := [⟨0, 353, 4, 4578179, 5958065, 13928195568, 12654719215, 0⟩, ⟨1, 244, 2, 5958066, 6093272, 0, 0, 0⟩]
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
  | 0 => (baseRank_123_59, tailRank_123_59)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_31)
  | _ => (baseRank_123_59, tailRank_123_59)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => rank_eq_123_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1125150, 229665800, 89463060, 55048706050)
  | 1 => (212784, 25242256, 9444480, 3532372064)
  | _ => (1125150, 229665800, 89463060, 55048706050)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 35) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_349_123_59.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_204_69_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 35 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 35 6 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p35

namespace p36
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 20129⟩
  | _ => ⟨384, 129, 62, 4200000, 20129⟩
private def bonds : List AQInterval := [⟨0, 356, 4, 4709250, 6093272, 0, 0, 0⟩]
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
  | 0 => (baseRank_123_59, tailRank_123_59)
  | _ => (baseRank_123_59, tailRank_123_59)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => rank_eq_123_59.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1121250, 228304700, 89144150, 54573682150)
  | _ => (1121250, 228304700, 89144150, 54573682150)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 36) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_348_123_59.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 36 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 36 6 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p36

namespace p37
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 224, 2, 4840321, 6093272, 45644411949, 45484692894, 0⟩]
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
  | 0, _ => groupStats_202_69_31.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 37 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 37 6 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p37

namespace p38
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 227, 2, 4971392, 6093272, 52639603193, 52475540164, 0⟩]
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
  | 0, _ => groupStats_201_69_31.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 38 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 38 6 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p38

namespace p39
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 230, 2, 5102463, 6093272, 43001200286, 42837178942, 0⟩]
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
  | 0, _ => groupStats_200_69_31.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 39 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 39 6 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p39

namespace p40
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 233, 2, 5233534, 6093272, 33337197386, 33173223682, 0⟩]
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
  | 0, _ => groupStats_199_69_31.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 40 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 40 6 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p40

namespace p41
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 237, 2, 5364605, 6093272, 41657185870, 41487608114, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 41 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 41 6 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p41

namespace p42
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 238, 2, 5495676, 6093272, 27535588735, 27368900345, 0⟩]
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
  | 0 => (204048, 23486320, 9045872, 3179393984)
  | _ => (204048, 23486320, 9045872, 3179393984)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 42) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_197_69_31.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 42 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 42 6 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p42

namespace p43
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 241, 2, 5626747, 6093272, 17695585870, 17528980850, 0⟩]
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
  | 0 => (202800, 23240464, 8988928, 3130960352)
  | _ => (202800, 23240464, 8988928, 3130960352)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 43) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_196_69_31.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 43 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 43 6 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p43

namespace p44
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 244, 2, 5757818, 6093272, 7820383015, 7653869702, 0⟩]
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
  | 0 => (201552, 22995856, 8931984, 3083017184)
  | _ => (201552, 22995856, 8931984, 3083017184)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 44) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_195_69_31.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 44 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 44 6 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p44

theorem choose (d : Nat) (hd : 6 - 3 ≤ d) (hdHi : d ≤ 44)
    (hLive : lamStartExact d 6 2901 3100 ≤ 6093272) (hReg : Regular d 6 3) : HasBook d 6 3 := by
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
  | 42 => exact p42.offer
  | 43 => exact p43.offer
  | 44 => exact p44.offer
  | _ + 45 => omega

end R6H3

end Koala7000.Anchor25QCert.RegularHigh7040

end BundlePiece2

section BundlePiece3

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularHigh7040

namespace R7H1

namespace p6
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 225572⟩
  | _ => ⟨384, 129, 62, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 325, 8, 774019, 1252802, 72867415824, 68499809208, 0⟩, ⟨1, 200, 4, 1252803, 2194986, 35931819389, 35454653550, 0⟩, ⟨2, 185, 2, 2194987, 6093272, 182361238380, 182195051004, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1373022, 306366690, 114703302, 80603311488)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1373022, 306366690, 114703302, 80603311488)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_61, tailRank_122_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | _ => (baseRank_122_61, tailRank_122_61)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => rank_eq_122_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1222392, 267084003, 96758688, 69047191715)
  | 1 => (244800, 32555850, 10803500, 5170494750)
  | 2 => (244800, 32555850, 10803500, 5170494750)
  | _ => (1222392, 267084003, 96758688, 69047191715)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 6) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_378_122_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_233_68_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_233_68_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 6 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 6 7 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p6

namespace p7
private def book : Nat → BankSpec
  | 0 => ⟨191, 55, 25, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 225178⟩
  | _ => ⟨191, 55, 25, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 159, 3, 905090, 1122808, 14562920805, 14450273643, 0⟩, ⟨1, 198, 4, 1122809, 1943893, 45509606392, 45188897882, 0⟩, ⟨1, 200, 3, 1943894, 3465029, 30553128448, 30194806914, 0⟩, ⟨2, 239, 3, 3465030, 6093272, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.TailLow7040.baseRank_55_25, Koala7000.Anchor25QCert.TailLow7040.tailRank_55_25)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.TailLow7040.baseRank_55_25, Koala7000.Anchor25QCert.TailLow7040.tailRank_55_25)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.TailLow7040.rank_eq_55_25.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (132587, 14430221, 4712500, 1878510751)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (132587, 14430221, 4712500, 1878510751)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.TailLow7040.groupStats_191_55_25.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_48_24, tailRank_48_24)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | _ => (baseRank_48_24, tailRank_48_24)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => rank_eq_48_24.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (100625, 10432500, 3138900, 1304182500)
  | 1 => (243576, 32270658, 10748233, 5104045014)
  | 2 => (243576, 32270658, 10748233, 5104045014)
  | _ => (100625, 10432500, 3138900, 1304182500)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 7) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_184_48_24.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_232_68_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_232_68_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 7 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 7 7 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p7

namespace p8
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 1500⟩
  | 1 => ⟨191, 55, 25, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 150310⟩
  | 3 => ⟨239, 75, 34, 3200000, 225295⟩
  | _ => ⟨384, 129, 62, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 334, 8, 1036161, 1122963, 0, 0, 0⟩, ⟨1, 159, 3, 1122964, 1963575, 5583727995, 5475049245, 0⟩, ⟨2, 218, 4, 1963576, 3229336, 0, 0, 0⟩, ⟨3, 229, 3, 3229337, 6093272, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | 1 => (Koala7000.Anchor25QCert.TailLow7040.baseRank_55_25, Koala7000.Anchor25QCert.TailLow7040.tailRank_55_25)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.TailLow7040.rank_eq_55_25.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1373022, 306366690, 114703302, 80603311488)
  | 1 => (132587, 14430221, 4712500, 1878510751)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1373022, 306366690, 114703302, 80603311488)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.TailLow7040.groupStats_191_55_25.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_61, tailRank_122_61)
  | 1 => (baseRank_48_24, tailRank_48_24)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | _ => (baseRank_122_61, tailRank_122_61)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => rank_eq_122_61.symm
  | 1, _ => rank_eq_48_24.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1214704, 264181783, 96134658, 67951601743)
  | 1 => (100000, 10317500, 3119000, 1283022500)
  | 2 => (242352, 31986690, 10692966, 5038164438)
  | 3 => (242352, 31986690, 10692966, 5038164438)
  | _ => (1214704, 264181783, 96134658, 67951601743)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 8) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_376_122_61.symm
  | 1, _ => groupStats_183_48_24.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_231_68_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_231_68_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2901 3100 6093272 (384, 129, 62, 4200000) 8 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 8 7 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p8

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 9089⟩
  | 1 => ⟨239, 75, 34, 3200000, 2198⟩
  | 2 => ⟨239, 75, 34, 3200000, 225317⟩
  | _ => ⟨239, 75, 34, 3200000, 9089⟩
private def bonds : List AQInterval := [⟨0, 203, 4, 1167232, 2116999, 47806809300, 47328170220, 0⟩, ⟨1, 222, 4, 2117000, 3418263, 0, 0, 0⟩, ⟨2, 231, 3, 3418264, 6093272, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 9 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 9 7 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 225387⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 208, 4, 1298303, 2296356, 21377779883, 20902419655, 0⟩, ⟨0, 205, 3, 2296357, 3695590, 0, 0, 0⟩, ⟨1, 232, 3, 3695591, 6093272, 0, 0, 0⟩]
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
  | 0 => (239904, 31422426, 10582432, 4908100974)
  | 1 => (239904, 31422426, 10582432, 4908100974)
  | _ => (239904, 31422426, 10582432, 4908100974)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 7) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_229_68_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_229_68_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 10 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 7 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 225403⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 213, 4, 1429374, 2435241, 6875817655, 6402256576, 0⟩, ⟨0, 208, 3, 2435242, 3864799, 0, 0, 0⟩, ⟨1, 234, 3, 3864800, 6093272, 0, 0, 0⟩]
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
  | 0 => (238680, 31142130, 10527165, 4843913190)
  | 1 => (238680, 31142130, 10527165, 4843913190)
  | _ => (238680, 31142130, 10527165, 4843913190)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 7) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_228_68_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_228_68_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 11 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 7 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨377, 112, 54, 4100000, 149040⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 225361⟩
  | _ => ⟨377, 112, 54, 4100000, 149040⟩
private def bonds : List AQInterval := [⟨0, 336, 6, 1560445, 2478162, 46401630660, 43908209037, 0⟩, ⟨1, 212, 3, 2478163, 3794034, 52885806975, 52643814831, 0⟩, ⟨2, 235, 3, 3794035, 6093272, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_112_54, tailRank_112_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_112_54, tailRank_112_54)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_112_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1044890, 225339290, 76041240, 57906843280)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1044890, 225339290, 76041240, 57906843280)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_377_112_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_105_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_105_53)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_105_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_105_53)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_105_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (897237, 186615756, 61292115, 46375992054)
  | 1 => (237456, 30863058, 10471898, 4780284774)
  | 2 => (237456, 30863058, 10471898, 4780284774)
  | _ => (897237, 186615756, 61292115, 46375992054)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_365_105_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_227_68_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_227_68_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 12 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 7 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨377, 112, 54, 4100000, 1500⟩
  | 1 => ⟨384, 129, 62, 4200000, 29923⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 225596⟩
  | _ => ⟨377, 112, 54, 4100000, 1500⟩
private def bonds : List AQInterval := [⟨0, 332, 6, 1691516, 2048142, 0, 0, 0⟩, ⟨1, 325, 6, 2048143, 2923944, 66833864842, 64868289258, 0⟩, ⟨2, 197, 2, 2923945, 5357787, 80747007441, 80500635741, 0⟩, ⟨3, 249, 3, 5357788, 6093272, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_112_54, tailRank_112_54)
  | 1 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_112_54, tailRank_112_54)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_112_54.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1044890, 225339290, 76041240, 57906843280)
  | 1 => (1373022, 306366690, 114703302, 80603311488)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1044890, 225339290, 76041240, 57906843280)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_377_112_54.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_105_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_105_53)
  | 1 => (baseRank_122_61, tailRank_122_61)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_105_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_105_53)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_105_53.symm
  | 1, _ => rank_eq_122_61.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (894375, 185571126, 61092252, 45994702104)
  | 1 => (1195484, 256993503, 94574583, 65263146583)
  | 2 => (236232, 30585210, 10416631, 4717213278)
  | 3 => (236232, 30585210, 10416631, 4717213278)
  | _ => (894375, 185571126, 61092252, 45994702104)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_364_105_53.symm
  | 1, _ => groupStats_371_122_61.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_226_68_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_226_68_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2901 3100 6093272 (384, 129, 62, 4200000) 13 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 7 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 29869⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 225353⟩
  | _ => ⟨360, 122, 59, 4100000, 29869⟩
private def bonds : List AQInterval := [⟨0, 327, 6, 1822587, 2694140, 81363918345, 79497422448, 0⟩, ⟨1, 220, 3, 2694141, 4007686, 24968998255, 24727007699, 0⟩, ⟨2, 239, 3, 4007687, 6093272, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 14 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 7 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 13541⟩
  | 1 => ⟨239, 75, 34, 3200000, 225567⟩
  | 2 => ⟨239, 75, 34, 3200000, 225474⟩
  | _ => ⟨360, 122, 59, 4100000, 13541⟩
private def bonds : List AQInterval := [⟨0, 332, 6, 1953658, 2998229, 0, 0, 0⟩, ⟨1, 211, 3, 2998230, 4799713, 0, 0, 0⟩, ⟨2, 246, 3, 4799714, 6093272, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 15 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 7 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 13559⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 225603⟩
  | _ => ⟨384, 129, 62, 4200000, 13559⟩
private def bonds : List AQInterval := [⟨0, 348, 6, 2084729, 3180684, 186306479216, 184097117048, 0⟩, ⟨1, 204, 2, 3180685, 5258806, 144783611949, 144611593437, 0⟩, ⟨2, 247, 3, 5258807, 6093272, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1373022, 306366690, 114703302, 80603311488)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1373022, 306366690, 114703302, 80603311488)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_61, tailRank_122_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | _ => (baseRank_122_61, tailRank_122_61)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => rank_eq_122_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1183952, 252726663, 93638538, 63684408095)
  | 1 => (232560, 29759010, 10250830, 4531315830)
  | 2 => (232560, 29759010, 10250830, 4531315830)
  | _ => (1183952, 252726663, 93638538, 63684408095)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_368_122_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_223_68_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_223_68_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 16 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 16 7 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 29869⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 225624⟩
  | _ => ⟨384, 129, 62, 4200000, 29869⟩
private def bonds : List AQInterval := [⟨0, 352, 6, 2215800, 3320273, 62893729419, 60715963290, 0⟩, ⟨1, 206, 2, 3320274, 5444040, 133033211949, 132862651221, 0⟩, ⟨2, 249, 3, 5444041, 6093272, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1373022, 306366690, 114703302, 80603311488)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1373022, 306366690, 114703302, 80603311488)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_61, tailRank_122_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | _ => (baseRank_122_61, tailRank_122_61)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => rank_eq_122_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1180108, 251312071, 93326523, 63163838239)
  | 1 => (231336, 29486058, 10195563, 4470447534)
  | 2 => (231336, 29486058, 10195563, 4470447534)
  | _ => (1180108, 251312071, 93326523, 63163838239)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_367_122_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_222_68_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_222_68_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 17 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 7 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 29855⟩
  | 1 => ⟨239, 75, 34, 3200000, 225545⟩
  | 2 => ⟨239, 75, 34, 3200000, 225456⟩
  | _ => ⟨384, 129, 62, 4200000, 29855⟩
private def bonds : List AQInterval := [⟨0, 362, 6, 2346871, 3230579, 0, 0, 0⟩, ⟨1, 216, 3, 3230580, 4981690, 0, 0, 0⟩, ⟨2, 250, 3, 4981691, 6093272, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1373022, 306366690, 114703302, 80603311488)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1373022, 306366690, 114703302, 80603311488)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_61, tailRank_122_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | _ => (baseRank_122_61, tailRank_122_61)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => rank_eq_122_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1176264, 249901323, 93014508, 62646093723)
  | 1 => (230112, 29214330, 10140296, 4410123918)
  | 2 => (230112, 29214330, 10140296, 4410123918)
  | _ => (1176264, 249901323, 93014508, 62646093723)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_366_122_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_221_68_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_221_68_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 18 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 18 7 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 2201⟩
  | 1 => ⟨239, 75, 34, 3200000, 225333⟩
  | 2 => ⟨239, 75, 34, 3200000, 225634⟩
  | _ => ⟨360, 122, 59, 4100000, 2201⟩
private def bonds : List AQInterval := [⟨0, 334, 5, 2477942, 3466855, 282182652325, 280588101428, 0⟩, ⟨1, 231, 3, 3466856, 5176125, 0, 0, 0⟩, ⟨2, 244, 3, 5176126, 6093272, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 19 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 19 7 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 44563⟩
  | 1 => ⟨239, 75, 34, 3200000, 100313⟩
  | 2 => ⟨239, 75, 34, 3200000, 225691⟩
  | _ => ⟨360, 122, 59, 4100000, 44563⟩
private def bonds : List AQInterval := [⟨0, 339, 5, 2609013, 3644494, 198001452325, 196415052632, 0⟩, ⟨1, 235, 3, 3644495, 5413517, 0, 0, 0⟩, ⟨2, 245, 3, 5413518, 6093272, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 20 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 7 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 2229⟩
  | 1 => ⟨239, 75, 34, 3200000, 2913⟩
  | 2 => ⟨239, 75, 34, 3200000, 225734⟩
  | _ => ⟨384, 129, 62, 4200000, 2229⟩
private def bonds : List AQInterval := [⟨0, 358, 5, 2740084, 3764378, 332097768060, 330227496296, 0⟩, ⟨1, 237, 3, 3764379, 5546122, 0, 0, 0⟩, ⟨2, 245, 3, 5546123, 6093272, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1373022, 306366690, 114703302, 80603311488)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1373022, 306366690, 114703302, 80603311488)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_61, tailRank_122_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | _ => (baseRank_122_61, tailRank_122_61)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => rank_eq_122_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1164732, 245692143, 92078463, 61109735335)
  | 1 => (226440, 28406490, 9974495, 4232396670)
  | 2 => (226440, 28406490, 9974495, 4232396670)
  | _ => (1164732, 245692143, 92078463, 61109735335)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_363_122_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_218_68_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_218_68_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 21 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 7 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 44544⟩
  | 1 => ⟨239, 75, 34, 3200000, 225560⟩
  | 2 => ⟨239, 75, 34, 3200000, 225807⟩
  | _ => ⟨384, 129, 62, 4200000, 44544⟩
private def bonds : List AQInterval := [⟨0, 359, 5, 2871155, 3693043, 208160051649, 206334679791, 0⟩, ⟨1, 223, 3, 3693044, 5353375, 0, 0, 0⟩, ⟨2, 238, 3, 5353376, 6093272, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1373022, 306366690, 114703302, 80603311488)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1373022, 306366690, 114703302, 80603311488)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_61, tailRank_122_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | _ => (baseRank_122_61, tailRank_122_61)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => rank_eq_122_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1160888, 244296771, 91766448, 60603215299)
  | 1 => (225216, 28139658, 9919228, 4174227294)
  | 2 => (225216, 28139658, 9919228, 4174227294)
  | _ => (1160888, 244296771, 91766448, 60603215299)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_362_122_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_217_68_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_217_68_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 22 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 7 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 2913⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 2913⟩
private def bonds : List AQInterval := [⟨0, 225, 3, 3002226, 4140424, 9416706975, 9061007679, 0⟩, ⟨1, 213, 2, 4140425, 6093272, 66774740376, 66530102111, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 23 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 7 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 44576⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 44576⟩
private def bonds : List AQInterval := [⟨0, 358, 5, 3133297, 4165961, 69043578149, 67281576622, 0⟩, ⟨1, 220, 2, 4165962, 6064502, 83929200286, 83760101312, 0⟩, ⟨1, 247, 2, 6064503, 6093272, 0, 0, 0⟩]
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
  | 0 => (baseRank_122_61, tailRank_122_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | _ => (baseRank_122_61, tailRank_122_61)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => rank_eq_122_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1153200, 241517559, 91142418, 59598528239)
  | 1 => (222768, 27609666, 9808694, 4059483414)
  | _ => (1153200, 241517559, 91142418, 59598528239)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_360_122_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_215_68_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 24 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 7 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 1500⟩
  | 1 => ⟨384, 129, 62, 4200000, 66774⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 362, 5, 3264368, 3651646, 0, 0, 0⟩, ⟨1, 323, 4, 3651647, 4966705, 176934566928, 175713712528, 0⟩, ⟨2, 234, 2, 4966706, 6093272, 52015583015, 51843586735, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | 1 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1373022, 306366690, 114703302, 80603311488)
  | 1 => (1373022, 306366690, 114703302, 80603311488)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1373022, 306366690, 114703302, 80603311488)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_61, tailRank_122_61)
  | 1 => (baseRank_122_61, tailRank_122_61)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | _ => (baseRank_122_61, tailRank_122_61)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => rank_eq_122_61.symm
  | 1, _ => rank_eq_122_61.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1149356, 240133719, 90830403, 59100345839)
  | 1 => (1149356, 240133719, 90830403, 59100345839)
  | 2 => (221544, 27346506, 9753427, 4002904014)
  | _ => (1149356, 240133719, 90830403, 59100345839)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_359_122_61.symm
  | 1, _ => groupStats_359_122_61.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_214_68_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 25 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 7 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p25

namespace p26
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 1500⟩
  | 1 => ⟨360, 122, 59, 4100000, 29910⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨384, 129, 62, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 366, 5, 3395439, 3501728, 0, 0, 0⟩, ⟨1, 328, 4, 3501729, 4661566, 236948389829, 235770108121, 0⟩, ⟨2, 215, 2, 4661567, 6093272, 22540432500, 22391738532, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | 1 => (baseRank_122_59, tailRank_122_59)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | 1, _ => rank_eq_122_59.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1373022, 306366690, 114703302, 80603311488)
  | 1 => (1152000, 241264960, 90996920, 59536356160)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1373022, 306366690, 114703302, 80603311488)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | 1, _ => groupStats_360_122_59.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_61, tailRank_122_61)
  | 1 => (baseRank_115_58, tailRank_115_58)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | _ => (baseRank_122_61, tailRank_122_61)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => rank_eq_122_61.symm
  | 1, _ => rank_eq_115_58.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1145512, 238753723, 90518388, 58604927275)
  | 1 => (949605, 184909481, 70693387, 42369508399)
  | 2 => (220320, 27084570, 9698160, 3946849710)
  | _ => (1145512, 238753723, 90518388, 58604927275)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 26) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_358_122_61.symm
  | 1, _ => groupStats_334_115_58.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_213_68_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 26 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 26 7 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p26

namespace p27
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 4355⟩
  | 1 => ⟨239, 75, 34, 3200000, 2351⟩
  | _ => ⟨360, 122, 59, 4100000, 4355⟩
private def bonds : List AQInterval := [⟨0, 332, 4, 3526510, 5374100, 264135429034, 262930379204, 0⟩, ⟨1, 233, 2, 5374101, 6093272, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 27 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 27 7 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p27

namespace p28
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 44616⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨360, 122, 59, 4100000, 44616⟩
private def bonds : List AQInterval := [⟨0, 334, 4, 3657581, 4868041, 180126459390, 178941595422, 0⟩, ⟨1, 216, 2, 4868042, 6093272, 8447635440, 8301857040, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 28 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 28 7 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p28

namespace p29
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 66683⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨360, 122, 59, 4100000, 66683⟩
private def bonds : List AQInterval := [⟨0, 337, 4, 3788652, 5093031, 103009574600, 101838216175, 0⟩, ⟨1, 217, 2, 5093032, 6093272, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 29 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 29 7 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p29

namespace p30
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 6316⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨384, 129, 62, 4200000, 6316⟩
private def bonds : List AQInterval := [⟨0, 353, 4, 3919723, 5255332, 322098721941, 320687486191, 0⟩, ⟨1, 217, 2, 5255333, 6093272, 0, 0, 0⟩]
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
  | 0 => (baseRank_122_61, tailRank_122_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | _ => (baseRank_122_61, tailRank_122_61)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => rank_eq_122_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1130136, 233272179, 89270328, 56650737619)
  | 1 => (215424, 26049066, 9477092, 3727834494)
  | _ => (1130136, 233272179, 89270328, 56650737619)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 30) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_354_122_61.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_209_68_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 30 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 30 7 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p30

namespace p31
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 44595⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 44595⟩
private def bonds : List AQInterval := [⟨0, 356, 4, 4050794, 5168078, 232886538964, 231490494022, 0⟩, ⟨1, 230, 2, 5168079, 6093272, 25097200286, 24935400157, 0⟩]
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
  | 0 => (baseRank_122_61, tailRank_122_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | _ => (baseRank_122_61, tailRank_122_61)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => rank_eq_122_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1126292, 231911403, 88958313, 56169022915)
  | 1 => (214200, 25793250, 9421825, 3674368950)
  | _ => (1126292, 231911403, 88958313, 56169022915)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 31) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_353_122_61.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_208_68_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 31 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 31 7 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 13579⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 13579⟩
private def bonds : List AQInterval := [⟨0, 354, 4, 4181865, 5458728, 100700041406, 99357160719, 0⟩, ⟨1, 230, 2, 5458729, 6093272, 0, 0, 0⟩]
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
  | 0 => (baseRank_122_61, tailRank_122_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | _ => (baseRank_122_61, tailRank_122_61)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => rank_eq_122_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1122448, 230554471, 88646298, 55690025919)
  | 1 => (212976, 25538658, 9366558, 3621413814)
  | _ => (1122448, 230554471, 88646298, 55690025919)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 32) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_352_122_61.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_207_68_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 32 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 32 7 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p32

namespace p33
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 44613⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 44613⟩
private def bonds : List AQInterval := [⟨0, 357, 4, 4312936, 5650184, 11324058518, 9996419455, 0⟩, ⟨1, 233, 2, 5650185, 6093272, 0, 0, 0⟩]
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
  | 0 => (baseRank_122_61, tailRank_122_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | _ => (baseRank_122_61, tailRank_122_61)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => rank_eq_122_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1118604, 229201383, 88334283, 55213738943)
  | 1 => (211752, 25285290, 9311291, 3568966638)
  | _ => (1118604, 229201383, 88334283, 55213738943)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 33) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_351_122_61.symm
  | 1, _ => groupStats_206_68_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 33 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 33 7 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p33

namespace p34
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 66658⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 66658⟩
private def bonds : List AQInterval := [⟨0, 361, 4, 4444007, 5807885, 45348190128, 43990184138, 0⟩, ⟨1, 234, 2, 5807886, 6093272, 0, 0, 0⟩]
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
  | 0 => (baseRank_122_61, tailRank_122_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | _ => (baseRank_122_61, tailRank_122_61)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => rank_eq_122_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1114760, 227852139, 88022268, 54740154299)
  | 1 => (210528, 25033146, 9256024, 3517024974)
  | _ => (1114760, 227852139, 88022268, 54740154299)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 34) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_350_122_61.symm
  | 1, _ => groupStats_205_68_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 34 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 34 7 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p34

namespace p35
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 99722⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 99722⟩
private def bonds : List AQInterval := [⟨0, 365, 4, 4575078, 5904512, 0, 0, 0⟩, ⟨1, 235, 2, 5904513, 6093272, 0, 0, 0⟩]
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
  | 0 => (baseRank_122_61, tailRank_122_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | _ => (baseRank_122_61, tailRank_122_61)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => rank_eq_122_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1110916, 226506739, 87710253, 54269264299)
  | 1 => (209304, 24782226, 9200757, 3465586374)
  | _ => (1110916, 226506739, 87710253, 54269264299)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 35) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_349_122_61.symm
  | 1, _ => groupStats_204_68_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 35 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 35 7 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p35

namespace p36
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 99721⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 99721⟩
private def bonds : List AQInterval := [⟨0, 368, 4, 4706149, 5945792, 0, 0, 0⟩, ⟨1, 236, 2, 5945793, 6093272, 0, 0, 0⟩]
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
  | 0 => (baseRank_122_61, tailRank_122_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | _ => (baseRank_122_61, tailRank_122_61)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => rank_eq_122_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1107072, 225165183, 87398238, 53801061255)
  | 1 => (208080, 24532530, 9145490, 3414648390)
  | _ => (1107072, 225165183, 87398238, 53801061255)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 36) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_348_122_61.symm
  | 1, _ => groupStats_203_68_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 36 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 36 7 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p36

namespace p37
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 227, 2, 4837220, 5644163, 33596403193, 33434702711, 0⟩, ⟨0, 233, 2, 5644164, 6093272, 0, 0, 0⟩]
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
  | 0, _ => groupStats_202_68_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 37 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 37 7 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p37

namespace p38
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 20078⟩
  | 1 => ⟨239, 75, 34, 3200000, 225999⟩
  | _ => ⟨239, 75, 34, 3200000, 20078⟩
private def bonds : List AQInterval := [⟨0, 222, 2, 4968291, 5848590, 22262017809, 22107526053, 0⟩, ⟨1, 171, 1, 5848591, 6093272, 90479850795, 90409391235, 0⟩]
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
  | 0 => (205632, 24036810, 9034956, 3314264478)
  | 1 => (205632, 24036810, 9034956, 3314264478)
  | _ => (205632, 24036810, 9034956, 3314264478)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 38) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_201_68_33.symm
  | 1, _ => groupStats_201_68_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 38 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 38 7 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p38

namespace p39
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 2231⟩
  | _ => ⟨384, 129, 62, 4200000, 2231⟩
private def bonds : List AQInterval := [⟨0, 351, 3, 5099362, 6093272, 519293810608, 518216736110, 0⟩]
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
  | 0 => (baseRank_122_61, tailRank_122_61)
  | _ => (baseRank_122_61, tailRank_122_61)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => rank_eq_122_61.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1095540, 221163579, 86462193, 52412496979)
  | _ => (1095540, 221163579, 86462193, 52412496979)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 39) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_345_122_61.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 39 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 39 7 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p39

namespace p40
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 235, 2, 5230433, 6058697, 18335591610, 18171185970, 0⟩, ⟨0, 241, 2, 6058698, 6093272, 0, 0, 0⟩]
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
  | 0, _ => groupStats_199_68_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 40 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 40 7 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p40

namespace p41
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 236, 2, 5361504, 5680133, 19849188735, 19683453939, 0⟩, ⟨0, 239, 2, 5680134, 6093272, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 41 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 41 7 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p41

namespace p42
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 240, 2, 5492575, 5587703, 12015583015, 11848549235, 0⟩, ⟨1, 226, 2, 5587704, 6093272, 0, 0, 0⟩]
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
  | 0 => (200736, 23060058, 8813888, 3119396334)
  | 1 => (200736, 23060058, 8813888, 3119396334)
  | _ => (200736, 23060058, 8813888, 3119396334)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 42) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_197_68_33.symm
  | 1, _ => groupStats_197_68_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 42 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 42 7 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p42

namespace p43
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 2262⟩
  | _ => ⟨239, 75, 34, 3200000, 2262⟩
private def bonds : List AQInterval := [⟨0, 228, 2, 5623646, 6093272, 0, 0, 0⟩]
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
  | 0 => (199512, 22818930, 8758621, 3071894118)
  | _ => (199512, 22818930, 8758621, 3071894118)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 43) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_196_68_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 43 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 43 7 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p43

namespace p44
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨239, 75, 34, 3200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 231, 2, 5754717, 6093272, 0, 0, 0⟩]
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
  | 0 => (198288, 22579026, 8703354, 3024872934)
  | _ => (198288, 22579026, 8703354, 3024872934)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 44) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_195_68_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 44 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 44 7 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p44

theorem choose (d : Nat) (hd : 7 - 1 ≤ d) (hdHi : d ≤ 44)
    (hLive : lamStartExact d 7 2901 3100 ≤ 6093272) (hReg : Regular d 7 1) : HasBook d 7 1 := by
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
  | 42 => exact p42.offer
  | 43 => exact p43.offer
  | 44 => exact p44.offer
  | _ + 45 => omega

end R7H1

end Koala7000.Anchor25QCert.RegularHigh7040

end BundlePiece3
