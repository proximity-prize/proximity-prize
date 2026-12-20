import ProximityPrize.SubmissionLower.FirstRated7040RegularTailBundle003
import ProximityPrize.SubmissionLower.FirstRated7040RegularTailCacheBundle000
import ProximityPrize.SubmissionLower.FirstRated7040RegularTailCacheBundle003
import ProximityPrize.SubmissionLower.FirstRated7040RegularTailCacheBundle004
import ProximityPrize.SubmissionLower.FirstRated7040RegularTailCacheBundle005
import ProximityPrize.SubmissionLower.FirstRated7040RegularTailCacheBundle007
import ProximityPrize.SubmissionLower.FirstRated7040RegularTailCore
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle001
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle002
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle003
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle004
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle005
import ProximityPrize.SubmissionLower.FirstRated7040RegularTailCacheBundle002
import ProximityPrize.SubmissionLower.FirstRated7040RegularTailCachePart73
import ProximityPrize.SubmissionLower.FirstRated7040RegularTailCacheBundle006
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle000
import ProximityPrize.SubmissionLower.FirstRated7040RegularTailCacheBundle001
import ProximityPrize.SubmissionLower.FirstRated7040TailLowCacheBundle000

section BundlePiece0

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularTail7040

namespace R13H6

namespace p7
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 268803⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 190, 2, 891484, 2069578, 62993664299, 62749495124, 0⟩, ⟨1, 187, 2, 2069579, 2856595, 0, 0, 0⟩, ⟨2, 200, 2, 2856596, 4143880, 0, 0, 0⟩, ⟨1, 210, 1, 4143881, 5573316, 0, 0, 0⟩]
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
  | 0 => (baseRank_62_28, tailRank_62_28)
  | 1 => (baseRank_62_28, tailRank_62_28)
  | 2 => (baseRank_62_28, tailRank_62_28)
  | _ => (baseRank_62_28, tailRank_62_28)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 6)
  | 0, _ => rank_eq_62_28.symm
  | 1, _ => rank_eq_62_28.symm
  | 2, _ => rank_eq_62_28.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (205030, 26874155, 8231650, 4237258585)
  | 1 => (205030, 26874155, 8231650, 4237258585)
  | 2 => (205030, 26874155, 8231650, 4237258585)
  | _ => (205030, 26874155, 8231650, 4237258585)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 7) (b.w - 13) (b.u - 6)
  | 0, _ => groupStats_232_62_28.symm
  | 1, _ => groupStats_232_62_28.symm
  | 2, _ => groupStats_232_62_28.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 7 13 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 7 13 6 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p7

namespace p8
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 268866⟩
  | 2 => ⟨239, 75, 34, 3200000, 268799⟩
  | 3 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 192, 2, 1022555, 2204988, 53423404650, 53180422785, 0⟩, ⟨1, 190, 2, 2204989, 3109537, 0, 0, 0⟩, ⟨2, 203, 2, 3109538, 4417263, 0, 0, 0⟩, ⟨3, 211, 1, 4417264, 5573316, 0, 0, 0⟩]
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
  | 0 => (baseRank_62_28, tailRank_62_28)
  | 1 => (baseRank_62_28, tailRank_62_28)
  | 2 => (baseRank_62_28, tailRank_62_28)
  | 3 => (baseRank_62_28, tailRank_62_28)
  | _ => (baseRank_62_28, tailRank_62_28)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 6)
  | 0, _ => rank_eq_62_28.symm
  | 1, _ => rank_eq_62_28.symm
  | 2, _ => rank_eq_62_28.symm
  | 3, _ => rank_eq_62_28.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (204015, 26638675, 8190035, 4182627225)
  | 1 => (204015, 26638675, 8190035, 4182627225)
  | 2 => (204015, 26638675, 8190035, 4182627225)
  | 3 => (204015, 26638675, 8190035, 4182627225)
  | _ => (204015, 26638675, 8190035, 4182627225)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 8) (b.w - 13) (b.u - 6)
  | 0, _ => groupStats_231_62_28.symm
  | 1, _ => groupStats_231_62_28.symm
  | 2, _ => groupStats_231_62_28.symm
  | 3, _ => groupStats_231_62_28.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2031 2600 5573316 (323, 109, 54, 4200000) 8 13 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 8 13 6 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p8

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 268851⟩
  | 2 => ⟨239, 75, 34, 3200000, 268826⟩
  | 3 => ⟨239, 75, 34, 3200000, 268860⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 195, 2, 1153626, 2328549, 43679404650, 43437631650, 0⟩, ⟨1, 192, 2, 2328550, 3301625, 0, 0, 0⟩, ⟨2, 204, 2, 3301626, 4598326, 0, 0, 0⟩, ⟨3, 217, 2, 4598327, 5573316, 0, 0, 0⟩]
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
  | 0 => (baseRank_62_28, tailRank_62_28)
  | 1 => (baseRank_62_28, tailRank_62_28)
  | 2 => (baseRank_62_28, tailRank_62_28)
  | 3 => (baseRank_62_28, tailRank_62_28)
  | _ => (baseRank_62_28, tailRank_62_28)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 6)
  | 0, _ => rank_eq_62_28.symm
  | 1, _ => rank_eq_62_28.symm
  | 2, _ => rank_eq_62_28.symm
  | 3, _ => rank_eq_62_28.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (203000, 26404210, 8148420, 4128465810)
  | 1 => (203000, 26404210, 8148420, 4128465810)
  | 2 => (203000, 26404210, 8148420, 4128465810)
  | 3 => (203000, 26404210, 8148420, 4128465810)
  | _ => (203000, 26404210, 8148420, 4128465810)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 13) (b.u - 6)
  | 0, _ => groupStats_230_62_28.symm
  | 1, _ => groupStats_230_62_28.symm
  | 2, _ => groupStats_230_62_28.symm
  | 3, _ => groupStats_230_62_28.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2031 2600 5573316 (323, 109, 54, 4200000) 9 13 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 9 13 6 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 268868⟩
  | 2 => ⟨239, 75, 34, 3200000, 268774⟩
  | 3 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 198, 2, 1284697, 2392695, 33935404650, 33694840515, 0⟩, ⟨1, 192, 2, 2392696, 3368873, 0, 0, 0⟩, ⟨2, 207, 2, 3368874, 4643924, 0, 0, 0⟩, ⟨3, 214, 1, 4643925, 5573316, 0, 0, 0⟩]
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
  | 0 => (baseRank_62_28, tailRank_62_28)
  | 1 => (baseRank_62_28, tailRank_62_28)
  | 2 => (baseRank_62_28, tailRank_62_28)
  | 3 => (baseRank_62_28, tailRank_62_28)
  | _ => (baseRank_62_28, tailRank_62_28)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 6)
  | 0, _ => rank_eq_62_28.symm
  | 1, _ => rank_eq_62_28.symm
  | 2, _ => rank_eq_62_28.symm
  | 3, _ => rank_eq_62_28.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (201985, 26170760, 8106805, 4074772310)
  | 1 => (201985, 26170760, 8106805, 4074772310)
  | 2 => (201985, 26170760, 8106805, 4074772310)
  | 3 => (201985, 26170760, 8106805, 4074772310)
  | _ => (201985, 26170760, 8106805, 4074772310)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 13) (b.u - 6)
  | 0, _ => groupStats_229_62_28.symm
  | 1, _ => groupStats_229_62_28.symm
  | 2, _ => groupStats_229_62_28.symm
  | 3, _ => groupStats_229_62_28.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2031 2600 5573316 (323, 109, 54, 4200000) 10 13 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 13 6 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 268861⟩
  | 2 => ⟨239, 75, 34, 3200000, 268776⟩
  | 3 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 198, 2, 1415768, 2367491, 24191404650, 23952049380, 0⟩, ⟨1, 192, 2, 2367492, 3285627, 0, 0, 0⟩, ⟨2, 206, 2, 3285628, 4522460, 0, 0, 0⟩, ⟨3, 191, 1, 4522461, 5573316, 0, 0, 0⟩]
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
  | 0 => (baseRank_62_28, tailRank_62_28)
  | 1 => (baseRank_62_28, tailRank_62_28)
  | 2 => (baseRank_62_28, tailRank_62_28)
  | 3 => (baseRank_62_28, tailRank_62_28)
  | _ => (baseRank_62_28, tailRank_62_28)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 6)
  | 0, _ => rank_eq_62_28.symm
  | 1, _ => rank_eq_62_28.symm
  | 2, _ => rank_eq_62_28.symm
  | 3, _ => rank_eq_62_28.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (200970, 25938325, 8065190, 4021544695)
  | 1 => (200970, 25938325, 8065190, 4021544695)
  | 2 => (200970, 25938325, 8065190, 4021544695)
  | 3 => (200970, 25938325, 8065190, 4021544695)
  | _ => (200970, 25938325, 8065190, 4021544695)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 13) (b.u - 6)
  | 0, _ => groupStats_228_62_28.symm
  | 1, _ => groupStats_228_62_28.symm
  | 2, _ => groupStats_228_62_28.symm
  | 3, _ => groupStats_228_62_28.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2031 2600 5573316 (323, 109, 54, 4200000) 11 13 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 13 6 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 268877⟩
  | 2 => ⟨239, 75, 34, 3200000, 268796⟩
  | 3 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 206, 2, 1546839, 2337085, 14447404650, 14209258245, 0⟩, ⟨1, 191, 2, 2337086, 3185732, 0, 0, 0⟩, ⟨2, 204, 2, 3185733, 4407757, 0, 0, 0⟩, ⟨3, 196, 1, 4407758, 5573316, 124220602324, 124126713809, 0⟩]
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
  | 0 => (baseRank_62_28, tailRank_62_28)
  | 1 => (baseRank_62_28, tailRank_62_28)
  | 2 => (baseRank_62_28, tailRank_62_28)
  | 3 => (baseRank_62_28, tailRank_62_28)
  | _ => (baseRank_62_28, tailRank_62_28)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 6)
  | 0, _ => rank_eq_62_28.symm
  | 1, _ => rank_eq_62_28.symm
  | 2, _ => rank_eq_62_28.symm
  | 3, _ => rank_eq_62_28.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (199955, 25706905, 8023575, 3968780935)
  | 1 => (199955, 25706905, 8023575, 3968780935)
  | 2 => (199955, 25706905, 8023575, 3968780935)
  | 3 => (199955, 25706905, 8023575, 3968780935)
  | _ => (199955, 25706905, 8023575, 3968780935)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 13) (b.u - 6)
  | 0, _ => groupStats_227_62_28.symm
  | 1, _ => groupStats_227_62_28.symm
  | 2, _ => groupStats_227_62_28.symm
  | 3, _ => groupStats_227_62_28.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2031 2600 5573316 (323, 109, 54, 4200000) 12 13 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 13 6 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 119681⟩
  | 2 => ⟨239, 75, 34, 3200000, 268811⟩
  | 3 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 205, 2, 1677910, 2309845, 4703404650, 4466467110, 0⟩, ⟨1, 190, 2, 2309846, 3065516, 0, 0, 0⟩, ⟨2, 202, 2, 3065517, 4238091, 0, 0, 0⟩, ⟨3, 201, 1, 4238092, 5573316, 141935793650, 141836263765, 0⟩]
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
  | 0 => (baseRank_62_28, tailRank_62_28)
  | 1 => (baseRank_62_28, tailRank_62_28)
  | 2 => (baseRank_62_28, tailRank_62_28)
  | 3 => (baseRank_62_28, tailRank_62_28)
  | _ => (baseRank_62_28, tailRank_62_28)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 6)
  | 0, _ => rank_eq_62_28.symm
  | 1, _ => rank_eq_62_28.symm
  | 2, _ => rank_eq_62_28.symm
  | 3, _ => rank_eq_62_28.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (198940, 25476500, 7981960, 3916479000)
  | 1 => (198940, 25476500, 7981960, 3916479000)
  | 2 => (198940, 25476500, 7981960, 3916479000)
  | 3 => (198940, 25476500, 7981960, 3916479000)
  | _ => (198940, 25476500, 7981960, 3916479000)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 13) (b.u - 6)
  | 0, _ => groupStats_226_62_28.symm
  | 1, _ => groupStats_226_62_28.symm
  | 2, _ => groupStats_226_62_28.symm
  | 3, _ => groupStats_226_62_28.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2031 2600 5573316 (323, 109, 54, 4200000) 13 13 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 13 6 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 79869⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 204, 2, 1808981, 2275629, 0, 0, 0⟩, ⟨1, 207, 2, 2275630, 2914317, 0, 0, 0⟩, ⟨2, 200, 2, 2914318, 4020932, 0, 0, 0⟩, ⟨0, 197, 1, 4020933, 5294595, 142764597969, 142666679904, 0⟩, ⟨0, 203, 1, 5294596, 5573316, 0, 0, 0⟩]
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
  | 0 => (baseRank_62_28, tailRank_62_28)
  | 1 => (baseRank_62_28, tailRank_62_28)
  | 2 => (baseRank_62_28, tailRank_62_28)
  | _ => (baseRank_62_28, tailRank_62_28)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 6)
  | 0, _ => rank_eq_62_28.symm
  | 1, _ => rank_eq_62_28.symm
  | 2, _ => rank_eq_62_28.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (197925, 25247110, 7940345, 3864636860)
  | 1 => (197925, 25247110, 7940345, 3864636860)
  | 2 => (197925, 25247110, 7940345, 3864636860)
  | _ => (197925, 25247110, 7940345, 3864636860)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 13) (b.u - 6)
  | 0, _ => groupStats_225_62_28.symm
  | 1, _ => groupStats_225_62_28.symm
  | 2, _ => groupStats_225_62_28.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 14 13 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 13 6 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨323, 109, 54, 4200000, 119183⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 206, 2, 1940052, 2257530, 0, 0, 0⟩, ⟨1, 205, 2, 2257531, 2632389, 0, 0, 0⟩, ⟨2, 267, 3, 2632390, 3600584, 0, 0, 0⟩, ⟨0, 188, 1, 3600585, 4803548, 142931008171, 142837119656, 0⟩, ⟨0, 194, 1, 4803549, 5573316, 103955008171, 103865955116, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (830060, 155883420, 58598540, 34510707000)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_62_28, tailRank_62_28)
  | 1 => (baseRank_62_28, tailRank_62_28)
  | 2 => (baseRank_96_48, tailRank_96_48)
  | _ => (baseRank_62_28, tailRank_62_28)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 6)
  | 0, _ => rank_eq_62_28.symm
  | 1, _ => rank_eq_62_28.symm
  | 2, _ => rank_eq_96_48.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (196910, 25018735, 7898730, 3813252485)
  | 1 => (196910, 25018735, 7898730, 3813252485)
  | 2 => (626661, 111065458, 39043592, 23366853734)
  | _ => (196910, 25018735, 7898730, 3813252485)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 13) (b.u - 6)
  | 0, _ => groupStats_224_62_28.symm
  | 1, _ => groupStats_224_62_28.symm
  | 2, _ => groupStats_308_96_48.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 15 13 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 13 6 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 2353⟩
  | 1 => ⟨239, 75, 34, 3200000, 7297⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 2353⟩
private def bonds : List AQInterval := [⟨0, 279, 3, 2071123, 3664120, 9112947451, 8123484365, 0⟩, ⟨1, 188, 1, 3664121, 4859384, 142931008171, 142837119656, 0⟩, ⟨2, 196, 1, 4859385, 5573316, 99267006706, 99177953651, 0⟩]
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
  | 0 => (baseRank_96_48, tailRank_96_48)
  | 1 => (baseRank_62_28, tailRank_62_28)
  | 2 => (baseRank_62_28, tailRank_62_28)
  | _ => (baseRank_96_48, tailRank_96_48)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 6)
  | 0, _ => rank_eq_96_48.symm
  | 1, _ => rank_eq_62_28.symm
  | 2, _ => rank_eq_62_28.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (624260, 110325950, 38890320, 23139085270)
  | 1 => (195895, 24791375, 7857115, 3762323845)
  | 2 => (195895, 24791375, 7857115, 3762323845)
  | _ => (624260, 110325950, 38890320, 23139085270)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 13) (b.u - 6)
  | 0, _ => groupStats_307_96_48.symm
  | 1, _ => groupStats_223_62_28.symm
  | 2, _ => groupStats_223_62_28.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 16 13 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 16 13 6 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 2353⟩
  | 1 => ⟨239, 75, 34, 3200000, 53361⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 2353⟩
private def bonds : List AQInterval := [⟨0, 282, 3, 2202194, 3739957, 0, 0, 0⟩, ⟨1, 186, 1, 3739958, 4927169, 139331011106, 139238734411, 0⟩, ⟨2, 200, 1, 4927170, 5573316, 106572600869, 106480324174, 0⟩]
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
  | 0 => (baseRank_96_48, tailRank_96_48)
  | 1 => (baseRank_62_28, tailRank_62_28)
  | 2 => (baseRank_62_28, tailRank_62_28)
  | _ => (baseRank_96_48, tailRank_96_48)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 6)
  | 0, _ => rank_eq_96_48.symm
  | 1, _ => rank_eq_62_28.symm
  | 2, _ => rank_eq_62_28.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (621859, 109588843, 38737048, 22912793421)
  | 1 => (194880, 24565030, 7815500, 3711848910)
  | 2 => (194880, 24565030, 7815500, 3711848910)
  | _ => (621859, 109588843, 38737048, 22912793421)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 13) (b.u - 6)
  | 0, _ => groupStats_306_96_48.symm
  | 1, _ => groupStats_222_62_28.symm
  | 2, _ => groupStats_222_62_28.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 17 13 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 13 6 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1572⟩
  | 1 => ⟨284, 88, 43, 2000000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 282, 3, 2333265, 3123659, 0, 0, 0⟩, ⟨1, 248, 2, 3123660, 4192128, 38437314563, 38157566131, 0⟩, ⟨2, 195, 1, 4192129, 5398969, 130716602324, 130621907899, 0⟩, ⟨2, 212, 1, 5398970, 5573316, 104249387963, 104152275808, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_43.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_284_88_43.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_96_48, tailRank_96_48)
  | 1 => (baseRank_75_37, tailRank_75_37)
  | 2 => (baseRank_62_28, tailRank_62_28)
  | _ => (baseRank_96_48, tailRank_96_48)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 6)
  | 0, _ => rank_eq_96_48.symm
  | 1, _ => rank_eq_75_37.symm
  | 2, _ => rank_eq_62_28.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (619458, 108854137, 38583776, 22687973385)
  | 1 => (340119, 51430093, 16583333, 9311559881)
  | 2 => (193865, 24339700, 7773885, 3661825650)
  | _ => (619458, 108854137, 38583776, 22687973385)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 13) (b.u - 6)
  | 0, _ => groupStats_305_96_48.symm
  | 1, _ => groupStats_266_75_37.symm
  | 2, _ => groupStats_221_62_28.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 18 13 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 18 13 6 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨323, 109, 54, 4200000, 7386⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 242, 2, 2464336, 3458335, 75445306720, 75155098529, 0⟩, ⟨1, 252, 2, 3458336, 4530643, 303230620560, 302813120274, 0⟩, ⟨2, 200, 1, 4530644, 5573316, 123276597969, 123181097634, 0⟩]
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
  | 0 => (baseRank_75_37, tailRank_75_37)
  | 1 => (baseRank_96_48, tailRank_96_48)
  | 2 => (baseRank_62_28, tailRank_62_28)
  | _ => (baseRank_75_37, tailRank_75_37)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 6)
  | 0, _ => rank_eq_75_37.symm
  | 1, _ => rank_eq_96_48.symm
  | 2, _ => rank_eq_62_28.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (338637, 51035881, 16509480, 9206699489)
  | 1 => (617057, 108121832, 38430504, 22464620360)
  | 2 => (192850, 24115385, 7732270, 3612252035)
  | _ => (338637, 51035881, 16509480, 9206699489)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 13) (b.u - 6)
  | 0, _ => groupStats_265_75_37.symm
  | 1, _ => groupStats_304_96_48.symm
  | 2, _ => groupStats_220_62_28.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 19 13 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 19 13 6 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨323, 109, 54, 4200000, 267605⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 244, 2, 2595407, 3693944, 66553306720, 66264863591, 0⟩, ⟨1, 265, 2, 3693945, 4796113, 321861752966, 321415656770, 0⟩, ⟨2, 203, 1, 4796114, 5573316, 120543795085, 120447488840, 0⟩]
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
  | 0 => (baseRank_75_37, tailRank_75_37)
  | 1 => (baseRank_96_48, tailRank_96_48)
  | 2 => (baseRank_62_28, tailRank_62_28)
  | _ => (baseRank_75_37, tailRank_75_37)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 6)
  | 0, _ => rank_eq_75_37.symm
  | 1, _ => rank_eq_96_48.symm
  | 2, _ => rank_eq_62_28.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (337155, 50643151, 16435627, 9102626039)
  | 1 => (614656, 107391928, 38277232, 22242729544)
  | 2 => (191835, 23892085, 7690655, 3563126035)
  | _ => (337155, 50643151, 16435627, 9102626039)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 13) (b.u - 6)
  | 0, _ => groupStats_264_75_37.symm
  | 1, _ => groupStats_303_96_48.symm
  | 2, _ => groupStats_219_62_28.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 20 13 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 13 6 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨323, 109, 54, 4200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 246, 2, 2726478, 3888655, 57661306720, 57374628653, 0⟩, ⟨1, 268, 2, 3888656, 4997162, 144306636375, 143633928165, 0⟩, ⟨2, 204, 1, 4997163, 5573316, 114047795085, 113952294750, 0⟩]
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
  | 0 => (baseRank_75_37, tailRank_75_37)
  | 1 => (baseRank_96_48, tailRank_96_48)
  | 2 => (baseRank_62_28, tailRank_62_28)
  | _ => (baseRank_75_37, tailRank_75_37)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 6)
  | 0, _ => rank_eq_75_37.symm
  | 1, _ => rank_eq_96_48.symm
  | 2, _ => rank_eq_62_28.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (335673, 50251903, 16361774, 8999336567)
  | 1 => (612255, 106664425, 38123960, 22022296135)
  | 2 => (190820, 23669800, 7649040, 3514445620)
  | _ => (335673, 50251903, 16361774, 8999336567)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 13) (b.u - 6)
  | 0, _ => groupStats_263_75_37.symm
  | 1, _ => groupStats_302_96_48.symm
  | 2, _ => groupStats_218_62_28.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 21 13 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 13 6 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨323, 109, 54, 4200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 248, 2, 2857549, 4059635, 54009024432, 53611002951, 0⟩, ⟨1, 270, 2, 4059636, 5144992, 116435177723, 115765104030, 0⟩, ⟨2, 204, 1, 5144993, 5573316, 105663796525, 105569908010, 0⟩]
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
  | 0 => (baseRank_75_37, tailRank_75_37)
  | 1 => (baseRank_96_48, tailRank_96_48)
  | 2 => (baseRank_62_28, tailRank_62_28)
  | _ => (baseRank_75_37, tailRank_75_37)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 6)
  | 0, _ => rank_eq_75_37.symm
  | 1, _ => rank_eq_96_48.symm
  | 2, _ => rank_eq_62_28.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (334191, 49862137, 16287921, 8896828109)
  | 1 => (609854, 105939323, 37970688, 21803315331)
  | 2 => (189805, 23448530, 7607425, 3466208760)
  | _ => (334191, 49862137, 16287921, 8896828109)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 13) (b.u - 6)
  | 0, _ => groupStats_262_75_37.symm
  | 1, _ => groupStats_301_96_48.symm
  | 2, _ => groupStats_217_62_28.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 22 13 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 13 6 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨323, 109, 54, 4200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 250, 2, 2988620, 4214273, 45117024432, 44720768013, 0⟩, ⟨1, 274, 2, 4214274, 5293654, 175353705894, 174678062996, 0⟩, ⟨2, 207, 1, 5293655, 5573316, 102959793650, 102865099225, 0⟩]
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
  | 0 => (baseRank_75_37, tailRank_75_37)
  | 1 => (baseRank_96_48, tailRank_96_48)
  | 2 => (baseRank_62_28, tailRank_62_28)
  | _ => (baseRank_75_37, tailRank_75_37)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 6)
  | 0, _ => rank_eq_75_37.symm
  | 1, _ => rank_eq_96_48.symm
  | 2, _ => rank_eq_62_28.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (332709, 49473853, 16214068, 8795097701)
  | 1 => (607453, 105216622, 37817416, 21585782330)
  | 2 => (188790, 23228275, 7565810, 3418413425)
  | _ => (332709, 49473853, 16214068, 8795097701)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 13) (b.u - 6)
  | 0, _ => groupStats_261_75_37.symm
  | 1, _ => groupStats_300_96_48.symm
  | 2, _ => groupStats_216_62_28.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 23 13 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 13 6 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨323, 109, 54, 4200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 252, 2, 3119691, 4356062, 36225024432, 35830533075, 0⟩, ⟨1, 276, 2, 4356063, 5461197, 150931595890, 150258261463, 0⟩, ⟨2, 207, 1, 5461198, 5573316, 94559795085, 94466712480, 0⟩]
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
  | 0 => (baseRank_75_37, tailRank_75_37)
  | 1 => (baseRank_96_48, tailRank_96_48)
  | 2 => (baseRank_62_28, tailRank_62_28)
  | _ => (baseRank_75_37, tailRank_75_37)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 6)
  | 0, _ => rank_eq_75_37.symm
  | 1, _ => rank_eq_96_48.symm
  | 2, _ => rank_eq_62_28.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (331227, 49087051, 16140215, 8694142379)
  | 1 => (605052, 104496322, 37664144, 21369692330)
  | 2 => (187775, 23009035, 7524195, 3371057585)
  | _ => (331227, 49087051, 16140215, 8694142379)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 13) (b.u - 6)
  | 0, _ => groupStats_260_75_37.symm
  | 1, _ => groupStats_299_96_48.symm
  | 2, _ => groupStats_215_62_28.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 24 13 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 13 6 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨323, 109, 54, 4200000, 1500⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 254, 2, 3250762, 4486290, 27333024432, 26940298137, 0⟩, ⟨1, 278, 2, 4486291, 5573316, 149185936264, 148512766844, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_284_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_37, tailRank_75_37)
  | 1 => (baseRank_96_48, tailRank_96_48)
  | _ => (baseRank_75_37, tailRank_75_37)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 6)
  | 0, _ => rank_eq_75_37.symm
  | 1, _ => rank_eq_96_48.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (329745, 48701731, 16066362, 8593959179)
  | 1 => (602651, 103778423, 37510872, 21155040529)
  | _ => (329745, 48701731, 16066362, 8593959179)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 13) (b.u - 6)
  | 0, _ => groupStats_259_75_37.symm
  | 1, _ => groupStats_298_96_48.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 25 13 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 13 6 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p25

namespace p26
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨323, 109, 54, 4200000, 1500⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 256, 2, 3381833, 4604650, 18441024432, 18050063199, 0⟩, ⟨1, 280, 2, 4604651, 5573316, 189761700391, 189084695595, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_284_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_37, tailRank_75_37)
  | 1 => (baseRank_96_48, tailRank_96_48)
  | _ => (baseRank_75_37, tailRank_75_37)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 6)
  | 0, _ => rank_eq_75_37.symm
  | 1, _ => rank_eq_96_48.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (328263, 48317893, 15992509, 8494545137)
  | 1 => (600250, 103062925, 37357600, 20941822125)
  | _ => (328263, 48317893, 15992509, 8494545137)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 26) (b.w - 13) (b.u - 6)
  | 0, _ => groupStats_258_75_37.symm
  | 1, _ => groupStats_297_96_48.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 26 13 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 26 13 6 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p26

namespace p27
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨323, 109, 54, 4200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 267, 2, 3512904, 4675371, 100261584444, 99925369908, 0⟩, ⟨1, 281, 2, 4675372, 5573316, 158876528570, 158436153144, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_300_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_80_37, tailRank_80_37)
  | 1 => (baseRank_96_48, tailRank_96_48)
  | _ => (baseRank_80_37, tailRank_80_37)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 6)
  | 0, _ => rank_eq_80_37.symm
  | 1, _ => rank_eq_96_48.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (391248, 60994978, 20278814, 11349184462)
  | 1 => (597849, 102349828, 37204328, 20730032316)
  | _ => (391248, 60994978, 20278814, 11349184462)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 27) (b.w - 13) (b.u - 6)
  | 0, _ => groupStats_273_80_37.symm
  | 1, _ => groupStats_296_96_48.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 27 13 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 27 13 6 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p27

namespace p28
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨323, 109, 54, 4200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 269, 2, 3643975, 4835838, 84210384444, 83876161260, 0⟩, ⟨1, 283, 2, 4835839, 5573316, 128623928570, 128186412735, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_300_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_80_37, tailRank_80_37)
  | 1 => (baseRank_96_48, tailRank_96_48)
  | _ => (baseRank_80_37, tailRank_80_37)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 6)
  | 0, _ => rank_eq_80_37.symm
  | 1, _ => rank_eq_96_48.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (389576, 60538522, 20190141, 11224571974)
  | 1 => (595448, 101639132, 37051056, 20519666300)
  | _ => (389576, 60538522, 20190141, 11224571974)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 28) (b.w - 13) (b.u - 6)
  | 0, _ => groupStats_272_80_37.symm
  | 1, _ => groupStats_295_96_48.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 28 13 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 28 13 6 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p28

namespace p29
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨323, 109, 54, 4200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 271, 2, 3775046, 4985088, 68159184444, 67826952612, 0⟩, ⟨1, 285, 2, 4985089, 5573316, 138015116431, 137571893721, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_300_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_80_37, tailRank_80_37)
  | 1 => (baseRank_96_48, tailRank_96_48)
  | _ => (baseRank_80_37, tailRank_80_37)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 6)
  | 0, _ => rank_eq_80_37.symm
  | 1, _ => rank_eq_96_48.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (387904, 60083738, 20101468, 11100870726)
  | 1 => (593047, 100930837, 36897784, 20310719275)
  | _ => (387904, 60083738, 20101468, 11100870726)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 29) (b.w - 13) (b.u - 6)
  | 0, _ => groupStats_271_80_37.symm
  | 1, _ => groupStats_294_96_48.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 29 13 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 29 13 6 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p29

namespace p30
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | 1 => ⟨323, 109, 54, 4200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 270, 2, 3906117, 4717197, 135874281276, 135492690831, 0⟩, ⟨1, 281, 2, 4717198, 5573316, 158746328570, 158305965451, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_87_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_87_41)
  | 1 => (baseRank_96_48, tailRank_96_48)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_87_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_87_41)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_87_41.symm
  | 1, _ => rank_eq_96_48.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (458955, 72761969, 25850608, 13678678699)
  | 1 => (590646, 100224943, 36744512, 20103186439)
  | _ => (458955, 72761969, 25850608, 13678678699)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 30) (b.w - 13) (b.u - 6)
  | 0, _ => groupStats_275_87_41.symm
  | 1, _ => groupStats_293_96_48.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 30 13 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 30 13 6 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p30

namespace p31
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | 1 => ⟨323, 109, 54, 4200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 275, 2, 4037188, 5022692, 123989466349, 123603424343, 0⟩, ⟨1, 285, 2, 5022693, 5573316, 98304128570, 97869478678, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_87_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_87_41)
  | 1 => (baseRank_96_48, tailRank_96_48)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_87_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_87_41)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_87_41.symm
  | 1, _ => rank_eq_96_48.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (456981, 72219119, 25736613, 13529394949)
  | 1 => (588245, 99521450, 36591240, 19897062990)
  | _ => (456981, 72219119, 25736613, 13529394949)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 31) (b.w - 13) (b.u - 6)
  | 0, _ => groupStats_274_87_41.symm
  | 1, _ => groupStats_292_96_48.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 31 13 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 31 13 6 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | 1 => ⟨323, 109, 54, 4200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 277, 2, 4168259, 5248546, 105039066349, 104655375377, 0⟩, ⟨1, 286, 2, 5248547, 5573316, 63397934655, 62968999975, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_87_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_87_41)
  | 1 => (baseRank_96_48, tailRank_96_48)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_87_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_87_41)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_87_41.symm
  | 1, _ => rank_eq_96_48.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (455007, 71678243, 25622618, 13381194925)
  | 1 => (585844, 98820358, 36437968, 19692344126)
  | _ => (455007, 71678243, 25622618, 13381194925)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 32) (b.w - 13) (b.u - 6)
  | 0, _ => groupStats_273_87_41.symm
  | 1, _ => groupStats_291_96_48.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 32 13 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 32 13 6 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p32

namespace p33
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | 1 => ⟨323, 109, 54, 4200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 280, 2, 4299330, 5445074, 88418261408, 88034670877, 0⟩, ⟨1, 287, 2, 5445075, 5573316, 28516940750, 28093722870, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_87_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_87_41)
  | 1 => (baseRank_96_48, tailRank_96_48)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_87_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_87_41)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_87_41.symm
  | 1, _ => rank_eq_96_48.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (453033, 71139341, 25508623, 13234074679)
  | 1 => (583443, 98121667, 36284696, 19489025045)
  | _ => (453033, 71139341, 25508623, 13234074679)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 33) (b.w - 13) (b.u - 6)
  | 0, _ => groupStats_272_87_41.symm
  | 1, _ => groupStats_290_96_48.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 33 13 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 33 13 6 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p33

namespace p34
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 282, 2, 4430401, 5573316, 83432272896, 82895061627, 0⟩]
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
  | 0, _ => groupStats_271_87_41.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 34 13 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 34 13 6 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p34

namespace p35
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 284, 2, 4561472, 5573316, 64481872896, 63947012661, 0⟩]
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
  | 0, _ => groupStats_270_87_41.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 35 13 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 35 13 6 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p35

namespace p36
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 290, 2, 4692543, 5573316, 196966274348, 196500772395, 0⟩]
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
  | 0 => (baseRank_96_48, tailRank_96_48)
  | _ => (baseRank_96_48, tailRank_96_48)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 6)
  | 0, _ => rank_eq_96_48.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (576240, 96040000, 35824880, 18887418480)
  | _ => (576240, 96040000, 35824880, 18887418480)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 36) (b.w - 13) (b.u - 6)
  | 0, _ => groupStats_287_96_48.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 36 13 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 36 13 6 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p36

namespace p37
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 288, 2, 4823614, 5573316, 187541486300, 187081620159, 0⟩]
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
  | 0 => (baseRank_96_48, tailRank_96_48)
  | _ => (baseRank_96_48, tailRank_96_48)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 6)
  | 0, _ => rank_eq_96_48.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (573839, 95350913, 35671608, 18689650511)
  | _ => (573839, 95350913, 35671608, 18689650511)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 37) (b.w - 13) (b.u - 6)
  | 0, _ => groupStats_286_96_48.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 37 13 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 37 13 6 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p37

namespace p38
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 289, 2, 4954685, 5573316, 153030092299, 152575869910, 0⟩]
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
  | 0 => (baseRank_96_48, tailRank_96_48)
  | _ => (baseRank_96_48, tailRank_96_48)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 6)
  | 0, _ => rank_eq_96_48.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571438, 94664227, 35518336, 18493258315)
  | _ => (571438, 94664227, 35518336, 18493258315)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 38) (b.w - 13) (b.u - 6)
  | 0, _ => groupStats_285_96_48.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 38 13 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 38 13 6 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p38

namespace p39
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 290, 2, 5085756, 5573316, 118497698312, 118049127218, 0⟩]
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
  | 0 => (baseRank_96_48, tailRank_96_48)
  | _ => (baseRank_96_48, tailRank_96_48)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 6)
  | 0, _ => rank_eq_96_48.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (569037, 93979942, 35365064, 18298237090)
  | _ => (569037, 93979942, 35365064, 18298237090)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 39) (b.w - 13) (b.u - 6)
  | 0, _ => groupStats_284_96_48.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 39 13 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 39 13 6 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p39

namespace p40
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 289, 2, 5216827, 5573316, 75304916431, 74867621328, 0⟩]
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
  | 0 => (baseRank_96_48, tailRank_96_48)
  | _ => (baseRank_96_48, tailRank_96_48)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 6)
  | 0, _ => rank_eq_96_48.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (566636, 93298058, 35211792, 18104582034)
  | _ => (566636, 93298058, 35211792, 18104582034)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 40) (b.w - 13) (b.u - 6)
  | 0, _ => groupStats_283_96_48.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 40 13 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 40 13 6 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p40

namespace p41
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 289, 2, 5347898, 5573316, 74800916431, 74363668968, 0⟩]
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
  | 0 => (baseRank_96_48, tailRank_96_48)
  | _ => (baseRank_96_48, tailRank_96_48)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 6)
  | 0, _ => rank_eq_96_48.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (564235, 92618575, 35058520, 17912288345)
  | _ => (564235, 92618575, 35058520, 17912288345)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 41) (b.w - 13) (b.u - 6)
  | 0, _ => groupStats_282_96_48.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 41 13 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 41 13 6 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p41

theorem choose (d : Nat) (hd : 13 - 6 ≤ d) (hdHi : d ≤ 41)
    (hLive : lamStartExact d 13 2031 2600 ≤ 5573316) (hReg : Regular d 13 6) : HasBook d 13 6 := by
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

end R13H6

end Koala7000.Anchor25QCert.RegularTail7040

end BundlePiece0

section BundlePiece1

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularTail7040

namespace R2H1

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 119768⟩
  | 2 => ⟨239, 75, 34, 3200000, 269128⟩
  | 3 => ⟨239, 75, 34, 3200000, 269089⟩
  | 4 => ⟨239, 75, 34, 3200000, 269095⟩
  | 5 => ⟨239, 75, 34, 3200000, 269262⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 323, 11, 1575450, 1670643, 132616624469, 128979216157, 0⟩, ⟨1, 221, 7, 1670644, 1821622, 20776390925, 20293810429, 0⟩, ⟨2, 215, 6, 1821623, 1980137, 48539785700, 48131086507, 0⟩, ⟨3, 222, 6, 1980138, 2206119, 20315776880, 19907077687, 0⟩, ⟨4, 217, 5, 2206120, 2488815, 73467936375, 73115962527, 0⟩, ⟨5, 162, 1, 2488816, 5573316, 358742236095, 358632659331, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_107_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_107_53)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
  | 5 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_107_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_107_53)
private theorem hpT : ∀ i, decide (i < 6) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_107_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_33.symm
  | 5, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_33.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (767745, 139186575, 53167950, 29697933375)
  | 1 => (266951, 35006128, 12565703, 5437681744)
  | 2 => (266951, 35006128, 12565703, 5437681744)
  | 3 => (266951, 35006128, 12565703, 5437681744)
  | 4 => (266951, 35006128, 12565703, 5437681744)
  | 5 => (266951, 35006128, 12565703, 5437681744)
  | _ => (767745, 139186575, 53167950, 29697933375)
private theorem hpS : ∀ i, decide (i < 6) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 2) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_311_107_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_227_73_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_227_73_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_227_73_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_227_73_33.symm
  | 5, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_227_73_33.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 6 book 2031 2600 5573316 (323, 109, 54, 4200000) 12 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 6)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 2 1 :=
  ⟨6, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | 1 => ⟨239, 75, 34, 3200000, 269097⟩
  | 2 => ⟨239, 75, 34, 3200000, 269076⟩
  | 3 => ⟨239, 75, 34, 3200000, 269095⟩
  | 4 => ⟨239, 75, 34, 3200000, 269160⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 224, 7, 1706521, 1870991, 14341278141, 13894120764, 0⟩, ⟨1, 218, 6, 1870992, 2053248, 57544559240, 57124238269, 0⟩, ⟨2, 225, 6, 2053249, 2278575, 29320550420, 28900229449, 0⟩, ⟨3, 219, 5, 2278576, 2584642, 79957521675, 79598906811, 0⟩, ⟨4, 167, 1, 2584643, 5573316, 366691030215, 366578132943, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_31)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_31)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (230256, 28116160, 10490000, 4050029200)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (230256, 28116160, 10490000, 4050029200)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_210_71_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_69_30, tailRank_69_30)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
  | _ => (baseRank_69_30, tailRank_69_30)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_69_30.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (202740, 23334940, 8960240, 3158957040)
  | 1 => (265557, 34689690, 12498366, 5365850318)
  | 2 => (265557, 34689690, 12498366, 5365850318)
  | 3 => (265557, 34689690, 12498366, 5365850318)
  | 4 => (265557, 34689690, 12498366, 5365850318)
  | _ => (202740, 23334940, 8960240, 3158957040)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 2) (b.u - 1)
  | 0, _ => groupStats_197_69_30.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_226_73_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_226_73_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_226_73_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_226_73_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 2031 2600 5573316 (323, 109, 54, 4200000) 13 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 2 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 269085⟩
  | 2 => ⟨239, 75, 34, 3200000, 269100⟩
  | 3 => ⟨239, 75, 34, 3200000, 269064⟩
  | 4 => ⟨239, 75, 34, 3200000, 269082⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 332, 10, 1837592, 2035150, 34480285405, 31181687213, 0⟩, ⟨1, 224, 6, 2035151, 2249887, 26318959240, 25902512195, 0⟩, ⟨2, 218, 5, 2249888, 2516302, 76712729025, 76357434669, 0⟩, ⟨3, 227, 5, 2516303, 2868954, 19938336375, 19593003543, 0⟩, ⟨4, 188, 2, 2868955, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_107_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_107_53)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_107_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_107_53)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_107_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (761805, 137342205, 52745220, 29125255005)
  | 1 => (264163, 34374646, 12431029, 5294650374)
  | 2 => (264163, 34374646, 12431029, 5294650374)
  | 3 => (264163, 34374646, 12431029, 5294650374)
  | 4 => (264163, 34374646, 12431029, 5294650374)
  | _ => (761805, 137342205, 52745220, 29125255005)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 2) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_309_107_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_225_73_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_225_73_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_225_73_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_225_73_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 2031 2600 5573316 (323, 109, 54, 4200000) 14 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 2 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 5068⟩
  | 1 => ⟨239, 75, 34, 3200000, 269062⟩
  | 2 => ⟨239, 75, 34, 3200000, 269082⟩
  | 3 => ⟨239, 75, 34, 3200000, 269097⟩
  | 4 => ⟨239, 75, 34, 3200000, 269106⟩
  | _ => ⟨323, 109, 54, 4200000, 5068⟩
private def bonds : List AQInterval := [⟨0, 301, 8, 1968663, 2184145, 363589983746, 361961162618, 0⟩, ⟨1, 230, 6, 2184146, 2400901, 0, 0, 0⟩, ⟨2, 223, 5, 2400902, 2717476, 49947929025, 49595955177, 0⟩, ⟨3, 216, 4, 2717477, 3140806, 84687312040, 84403685315, 0⟩, ⟨4, 190, 2, 3140807, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_107_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_107_53)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_107_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_107_53)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_107_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (758835, 136424475, 52533855, 28841676435)
  | 1 => (262769, 34060996, 12363692, 5224079124)
  | 2 => (262769, 34060996, 12363692, 5224079124)
  | 3 => (262769, 34060996, 12363692, 5224079124)
  | 4 => (262769, 34060996, 12363692, 5224079124)
  | _ => (758835, 136424475, 52533855, 28841676435)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 2) (b.u - 1)
  | 0, _ => groupStats_308_107_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_224_73_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_224_73_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_224_73_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_224_73_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 2031 2600 5573316 (323, 109, 54, 4200000) 15 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 2 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 4967⟩
  | 1 => ⟨239, 75, 34, 3200000, 269093⟩
  | 2 => ⟨239, 75, 34, 3200000, 269124⟩
  | 3 => ⟨239, 75, 34, 3200000, 269103⟩
  | 4 => ⟨239, 75, 34, 3200000, 269211⟩
  | _ => ⟨239, 75, 34, 3200000, 4967⟩
private def bonds : List AQInterval := [⟨0, 253, 7, 2099734, 2346830, 0, 0, 0⟩, ⟨1, 221, 5, 2346831, 2636087, 43458343725, 43113010893, 0⟩, ⟨2, 213, 4, 2636088, 2983233, 110479306160, 110190145255, 0⟩, ⟨3, 205, 3, 2983234, 3639890, 165577077415, 165349069199, 0⟩, ⟨4, 191, 2, 3639891, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (261375, 33748740, 12296355, 5154133780)
  | 1 => (261375, 33748740, 12296355, 5154133780)
  | 2 => (261375, 33748740, 12296355, 5154133780)
  | 3 => (261375, 33748740, 12296355, 5154133780)
  | 4 => (261375, 33748740, 12296355, 5154133780)
  | _ => (261375, 33748740, 12296355, 5154133780)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 2) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_223_73_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_223_73_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_223_73_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_223_73_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_223_73_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 2031 2600 5573316 (323, 109, 54, 4200000) 16 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 16 2 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 23901⟩
  | 1 => ⟨239, 75, 34, 3200000, 269075⟩
  | 2 => ⟨239, 75, 34, 3200000, 269109⟩
  | 3 => ⟨239, 75, 34, 3200000, 269142⟩
  | 4 => ⟨239, 75, 34, 3200000, 881⟩
  | _ => ⟨239, 75, 34, 3200000, 23901⟩
private def bonds : List AQInterval := [⟨0, 234, 6, 2230805, 2461291, 7099723960, 6671655137, 0⟩, ⟨1, 225, 5, 2461292, 2785465, 56437514325, 56078899461, 0⟩, ⟨2, 217, 4, 2785466, 3191876, 88175306160, 87888912345, 0⟩, ⟨3, 189, 2, 3191877, 4330857, 244194856020, 244028000493, 0⟩, ⟨4, 237, 3, 4330858, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (259981, 33437878, 12229018, 5084811554)
  | 1 => (259981, 33437878, 12229018, 5084811554)
  | 2 => (259981, 33437878, 12229018, 5084811554)
  | 3 => (259981, 33437878, 12229018, 5084811554)
  | 4 => (259981, 33437878, 12229018, 5084811554)
  | _ => (259981, 33437878, 12229018, 5084811554)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 2) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_222_73_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_222_73_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_222_73_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_222_73_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_222_73_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 2031 2600 5573316 (323, 109, 54, 4200000) 17 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 2 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 53340⟩
  | 1 => ⟨239, 75, 34, 3200000, 269123⟩
  | 2 => ⟨239, 75, 34, 3200000, 269063⟩
  | 3 => ⟨239, 75, 34, 3200000, 269277⟩
  | _ => ⟨239, 75, 34, 3200000, 53340⟩
private def bonds : List AQInterval := [⟨0, 249, 6, 2361876, 2678396, 2373244646, 1914274534, 0⟩, ⟨1, 214, 4, 2678397, 3009146, 113967300280, 113675372285, 0⟩, ⟨2, 224, 4, 3009147, 3497048, 76335288520, 76043360525, 0⟩, ⟨3, 167, 1, 3497049, 5573316, 300995037565, 300893208653, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (258587, 33128410, 12161681, 5016109658)
  | 1 => (258587, 33128410, 12161681, 5016109658)
  | 2 => (258587, 33128410, 12161681, 5016109658)
  | 3 => (258587, 33128410, 12161681, 5016109658)
  | _ => (258587, 33128410, 12161681, 5016109658)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 2) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_221_73_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_221_73_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_221_73_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_221_73_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2031 2600 5573316 (323, 109, 54, 4200000) 18 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 18 2 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 10797⟩
  | 1 => ⟨239, 75, 34, 3200000, 269101⟩
  | 2 => ⟨239, 75, 34, 3200000, 269036⟩
  | 3 => ⟨239, 75, 34, 3200000, 269160⟩
  | _ => ⟨239, 75, 34, 3200000, 10797⟩
private def bonds : List AQInterval := [⟨0, 228, 5, 2492947, 2859034, 66159092275, 65790517475, 0⟩, ⟨1, 219, 4, 2859035, 3270166, 95151294400, 94859366405, 0⟩, ⟨2, 231, 4, 3270167, 3801742, 28239294400, 27955667675, 0⟩, ⟨3, 195, 2, 3801743, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (257193, 32820336, 12094344, 4948025304)
  | 1 => (257193, 32820336, 12094344, 4948025304)
  | 2 => (257193, 32820336, 12094344, 4948025304)
  | 3 => (257193, 32820336, 12094344, 4948025304)
  | _ => (257193, 32820336, 12094344, 4948025304)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 2) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_220_73_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_220_73_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_220_73_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_220_73_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2031 2600 5573316 (323, 109, 54, 4200000) 19 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 19 2 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 79922⟩
  | 1 => ⟨239, 75, 34, 3200000, 269063⟩
  | 2 => ⟨239, 75, 34, 3200000, 269089⟩
  | 3 => ⟨239, 75, 34, 3200000, 269204⟩
  | _ => ⟨239, 75, 34, 3200000, 79922⟩
private def bonds : List AQInterval := [⟨0, 233, 5, 2624018, 3009260, 39394292275, 39029037983, 0⟩, ⟨1, 224, 4, 3009261, 3481943, 76335288520, 76043360525, 0⟩, ⟨2, 214, 3, 3481944, 4151718, 112047477415, 111826110215, 0⟩, ⟨3, 197, 2, 4151719, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (255799, 32513656, 12027007, 4880555704)
  | 1 => (255799, 32513656, 12027007, 4880555704)
  | 2 => (255799, 32513656, 12027007, 4880555704)
  | 3 => (255799, 32513656, 12027007, 4880555704)
  | _ => (255799, 32513656, 12027007, 4880555704)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 2) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_219_73_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_219_73_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_219_73_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_219_73_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2031 2600 5573316 (323, 109, 54, 4200000) 20 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 2 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 119713⟩
  | 1 => ⟨239, 75, 34, 3200000, 269054⟩
  | 2 => ⟨239, 75, 34, 3200000, 269076⟩
  | 3 => ⟨239, 75, 34, 3200000, 269230⟩
  | _ => ⟨239, 75, 34, 3200000, 119713⟩
private def bonds : List AQInterval := [⟨0, 238, 5, 2755089, 3126133, 12629492275, 12267558491, 0⟩, ⟨1, 227, 4, 3126134, 3627262, 50543294400, 50256900585, 0⟩, ⟨2, 217, 3, 3627263, 4340762, 94204277415, 93985123887, 0⟩, ⟨3, 198, 2, 4340763, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (254405, 32208370, 11959670, 4813698070)
  | 1 => (254405, 32208370, 11959670, 4813698070)
  | 2 => (254405, 32208370, 11959670, 4813698070)
  | 3 => (254405, 32208370, 11959670, 4813698070)
  | _ => (254405, 32208370, 11959670, 4813698070)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 2) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_218_73_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_218_73_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_218_73_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_218_73_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2031 2600 5573316 (323, 109, 54, 4200000) 21 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 2 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 10803⟩
  | 1 => ⟨239, 75, 34, 3200000, 269036⟩
  | 2 => ⟨239, 75, 34, 3200000, 269059⟩
  | 3 => ⟨239, 75, 34, 3200000, 269272⟩
  | _ => ⟨239, 75, 34, 3200000, 10803⟩
private def bonds : List AQInterval := [⟨0, 216, 4, 2886160, 3314480, 48431335560, 48161544285, 0⟩, ⟨1, 232, 4, 3314481, 3823727, 31727288520, 31440894705, 0⟩, ⟨2, 221, 3, 3823728, 4596692, 80092273005, 79873119477, 0⟩, ⟨3, 199, 2, 4596693, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (253011, 31904478, 11892333, 4747449614)
  | 1 => (253011, 31904478, 11892333, 4747449614)
  | 2 => (253011, 31904478, 11892333, 4747449614)
  | 3 => (253011, 31904478, 11892333, 4747449614)
  | _ => (253011, 31904478, 11892333, 4747449614)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 2) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_217_73_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_217_73_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_217_73_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_217_73_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2031 2600 5573316 (323, 109, 54, 4200000) 22 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 2 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 79930⟩
  | 1 => ⟨239, 75, 34, 3200000, 269106⟩
  | 2 => ⟨239, 75, 34, 3200000, 269107⟩
  | 3 => ⟨239, 75, 34, 3200000, 881⟩
  | _ => ⟨239, 75, 34, 3200000, 79930⟩
private def bonds : List AQInterval := [⟨0, 226, 4, 3017231, 3526042, 83298476760, 83001016173, 0⟩, ⟨1, 214, 3, 3526043, 4132104, 112047477415, 111826110215, 0⟩, ⟨2, 201, 2, 4132105, 5384375, 163900456020, 163743562017, 0⟩, ⟨3, 249, 3, 5384376, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (251617, 31601980, 11824996, 4681807548)
  | 1 => (251617, 31601980, 11824996, 4681807548)
  | 2 => (251617, 31601980, 11824996, 4681807548)
  | 3 => (251617, 31601980, 11824996, 4681807548)
  | _ => (251617, 31601980, 11824996, 4681807548)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 2) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_216_73_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_216_73_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_216_73_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_216_73_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2031 2600 5573316 (323, 109, 54, 4200000) 23 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 2 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 119728⟩
  | 1 => ⟨239, 75, 34, 3200000, 269083⟩
  | 2 => ⟨239, 75, 34, 3200000, 269300⟩
  | _ => ⟨239, 75, 34, 3200000, 119728⟩
private def bonds : List AQInterval := [⟨0, 230, 4, 3148302, 3706225, 60994476760, 60699783263, 0⟩, ⟨1, 218, 3, 3706226, 4398083, 97935473005, 97714105805, 0⟩, ⟨2, 171, 1, 4398084, 5573316, 252169439035, 252074251139, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (250223, 31300876, 11757659, 4616769084)
  | 1 => (250223, 31300876, 11757659, 4616769084)
  | 2 => (250223, 31300876, 11757659, 4616769084)
  | _ => (250223, 31300876, 11757659, 4616769084)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 2) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_215_73_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_215_73_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_215_73_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 24 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 2 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 179419⟩
  | 1 => ⟨239, 75, 34, 3200000, 269077⟩
  | 2 => ⟨239, 75, 34, 3200000, 269186⟩
  | _ => ⟨239, 75, 34, 3200000, 179419⟩
private def bonds : List AQInterval := [⟨0, 234, 4, 3279373, 3868380, 38690476760, 38398550353, 0⟩, ⟨1, 221, 3, 3868381, 4619694, 80092273005, 79873119477, 0⟩, ⟨2, 203, 2, 4619695, 5573316, 129186861900, 129036608913, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (248829, 31001166, 11690322, 4552331434)
  | 1 => (248829, 31001166, 11690322, 4552331434)
  | 2 => (248829, 31001166, 11690322, 4552331434)
  | _ => (248829, 31001166, 11690322, 4552331434)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 2) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_214_73_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_214_73_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_214_73_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 25 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 2 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p25

namespace p26
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 179402⟩
  | 1 => ⟨239, 75, 34, 3200000, 269054⟩
  | 2 => ⟨239, 75, 34, 3200000, 269202⟩
  | _ => ⟨239, 75, 34, 3200000, 179402⟩
private def bonds : List AQInterval := [⟨0, 238, 4, 3410444, 3988429, 16386476760, 16097317443, 0⟩, ⟨1, 224, 3, 3988430, 4769467, 62249073005, 62032133149, 0⟩, ⟨2, 204, 2, 4769468, 5573316, 111830064840, 111683132361, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (247435, 30702850, 11622985, 4488491810)
  | 1 => (247435, 30702850, 11622985, 4488491810)
  | 2 => (247435, 30702850, 11622985, 4488491810)
  | _ => (247435, 30702850, 11622985, 4488491810)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 26) (b.w - 2) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_213_73_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_213_73_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_213_73_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 26 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 26 2 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p26

namespace p27
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 16045⟩
  | 1 => ⟨239, 75, 34, 3200000, 269049⟩
  | 2 => ⟨239, 75, 34, 3200000, 269212⟩
  | _ => ⟨239, 75, 34, 3200000, 16045⟩
private def bonds : List AQInterval := [⟨0, 214, 3, 3541515, 4094445, 112047477415, 111826110215, 0⟩, ⟨1, 226, 3, 4094446, 4896580, 69711464185, 69490096985, 0⟩, ⟨2, 205, 2, 4896581, 5573316, 94473267780, 94329655809, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (246041, 30405928, 11555648, 4425247424)
  | 1 => (246041, 30405928, 11555648, 4425247424)
  | 2 => (246041, 30405928, 11555648, 4425247424)
  | _ => (246041, 30405928, 11555648, 4425247424)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 27) (b.w - 2) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_212_73_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_212_73_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_212_73_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 27 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 27 2 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p27

namespace p28
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 79944⟩
  | 1 => ⟨239, 75, 34, 3200000, 269003⟩
  | 2 => ⟨239, 75, 34, 3200000, 269257⟩
  | _ => ⟨239, 75, 34, 3200000, 79944⟩
private def bonds : List AQInterval := [⟨0, 218, 3, 3672586, 4332634, 97935473005, 97714105805, 0⟩, ⟨1, 232, 3, 4332635, 5164034, 34025064185, 33808124329, 0⟩, ⟨2, 206, 2, 5164035, 5573316, 77116470720, 76976179257, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (244647, 30110400, 11488311, 4362595488)
  | 1 => (244647, 30110400, 11488311, 4362595488)
  | 2 => (244647, 30110400, 11488311, 4362595488)
  | _ => (244647, 30110400, 11488311, 4362595488)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 28) (b.w - 2) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_211_73_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_211_73_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_211_73_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 28 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 28 2 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p28

namespace p29
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 179472⟩
  | 1 => ⟨239, 75, 34, 3200000, 269143⟩
  | 2 => ⟨239, 75, 34, 3200000, 269327⟩
  | _ => ⟨239, 75, 34, 3200000, 179472⟩
private def bonds : List AQInterval := [⟨0, 221, 3, 3803657, 4538140, 80092273005, 79873119477, 0⟩, ⟨1, 204, 2, 4538141, 5436416, 133161258960, 133009345719, 0⟩, ⟨2, 206, 2, 5436417, 5573316, 34454082480, 34323752541, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (243253, 29816266, 11420974, 4300533214)
  | 1 => (243253, 29816266, 11420974, 4300533214)
  | 2 => (243253, 29816266, 11420974, 4300533214)
  | _ => (243253, 29816266, 11420974, 4300533214)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 29) (b.w - 2) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_210_73_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_210_73_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_210_73_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 29 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 29 2 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p29

namespace p30
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 179444⟩
  | 1 => ⟨239, 75, 34, 3200000, 269125⟩
  | _ => ⟨239, 75, 34, 3200000, 179444⟩
private def bonds : List AQInterval := [⟨0, 225, 3, 3934728, 4737890, 94949855365, 94721855486, 0⟩, ⟨1, 207, 2, 4737891, 5573316, 123753256020, 123601342779, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (241859, 29523526, 11353637, 4239057814)
  | 1 => (241859, 29523526, 11353637, 4239057814)
  | _ => (241859, 29523526, 11353637, 4239057814)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 30) (b.w - 2) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_209_73_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_209_73_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 30 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 30 2 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p30

namespace p31
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 268885⟩
  | 2 => ⟨239, 75, 34, 3200000, 269035⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 265, 4, 4065799, 4425679, 0, 0, 0⟩, ⟨0, 273, 4, 4425680, 4855174, 0, 0, 0⟩, ⟨1, 273, 4, 4855175, 5460955, 0, 0, 0⟩, ⟨2, 280, 4, 5460956, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (240465, 29232180, 11286300, 4178166500)
  | 1 => (240465, 29232180, 11286300, 4178166500)
  | 2 => (240465, 29232180, 11286300, 4178166500)
  | _ => (240465, 29232180, 11286300, 4178166500)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 31) (b.w - 2) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_208_73_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_208_73_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_208_73_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 31 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 31 2 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 268940⟩
  | 2 => ⟨239, 75, 34, 3200000, 23888⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 270, 4, 4196870, 4560002, 0, 0, 0⟩, ⟨1, 264, 4, 4560003, 5024487, 0, 0, 0⟩, ⟨2, 278, 4, 5024488, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (239071, 28942228, 11218963, 4117856484)
  | 1 => (239071, 28942228, 11218963, 4117856484)
  | 2 => (239071, 28942228, 11218963, 4117856484)
  | _ => (239071, 28942228, 11218963, 4117856484)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 32) (b.w - 2) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_207_73_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_207_73_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_207_73_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 32 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 32 2 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p32

namespace p33
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 4970⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 270, 4, 4327941, 4628423, 0, 0, 0⟩, ⟨1, 267, 4, 4628424, 5116372, 0, 0, 0⟩, ⟨0, 263, 3, 5116373, 5573316, 31516180955, 31266510037, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (237677, 28653670, 11151626, 4058124978)
  | 1 => (237677, 28653670, 11151626, 4058124978)
  | _ => (237677, 28653670, 11151626, 4058124978)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 33) (b.w - 2) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_206_73_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_206_73_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 33 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 33 2 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p33

namespace p34
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 246, 3, 4459012, 4786672, 82969002610, 82721545364, 0⟩, ⟨0, 257, 3, 4786673, 5320645, 64885780955, 64631970121, 0⟩, ⟨0, 262, 3, 5320646, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (236283, 28366506, 11084289, 3998969194)
  | _ => (236283, 28366506, 11084289, 3998969194)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 34) (b.w - 2) (b.u - 1)
  | 0, _ => groupStats_205_73_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 34 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 34 2 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p34

namespace p35
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 251, 3, 4590083, 5020246, 71512993911, 71263504422, 0⟩, ⟨0, 261, 3, 5020247, 5573316, 23426589579, 23181346005, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (234889, 28080736, 11016952, 3940386344)
  | _ => (234889, 28080736, 11016952, 3940386344)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 35) (b.w - 2) (b.u - 1)
  | 0, _ => groupStats_204_73_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 35 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 35 2 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p35

namespace p36
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 255, 3, 4721154, 5214539, 56796189579, 56546806089, 0⟩, ⟨0, 266, 3, 5214540, 5573316, 12210580955, 11963305138, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (233495, 27796360, 10949615, 3882373640)
  | _ => (233495, 27796360, 10949615, 3882373640)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 36) (b.w - 2) (b.u - 1)
  | 0, _ => groupStats_203_73_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 36 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 36 2 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p36

namespace p37
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 260, 3, 4852225, 5386065, 45068180955, 44816828742, 0⟩, ⟨0, 263, 3, 5386066, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (232101, 27513378, 10882278, 3824928294)
  | _ => (232101, 27513378, 10882278, 3824928294)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 37) (b.w - 2) (b.u - 1)
  | 0, _ => groupStats_202_73_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 37 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 37 2 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p37

namespace p38
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 261, 3, 4983296, 5559456, 46824976665, 46571703369, 0⟩, ⟨0, 262, 3, 5559457, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (230707, 27231790, 10814941, 3768047518)
  | _ => (230707, 27231790, 10814941, 3768047518)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 38) (b.w - 2) (b.u - 1)
  | 0, _ => groupStats_201_73_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 38 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 38 2 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p38

namespace p39
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 265, 3, 5114367, 5573316, 31813772391, 31560664644, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (229313, 26951596, 10747604, 3711728524)
  | _ => (229313, 26951596, 10747604, 3711728524)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 39) (b.w - 2) (b.u - 1)
  | 0, _ => groupStats_200_73_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 39 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 39 2 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p39

namespace p40
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 269, 3, 5245438, 5573316, 16748168134, 16495239434, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (227919, 26672796, 10680267, 3655968524)
  | _ => (227919, 26672796, 10680267, 3655968524)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 40) (b.w - 2) (b.u - 1)
  | 0, _ => groupStats_199_73_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 40 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 40 2 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p40

namespace p41
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 272, 3, 5376509, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (226525, 26395390, 10612930, 3600764730)
  | _ => (226525, 26395390, 10612930, 3600764730)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 41) (b.w - 2) (b.u - 1)
  | 0, _ => groupStats_198_73_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 41 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 41 2 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p41

theorem choose (d : Nat) (hd : 2 - 1 ≤ d) (hdHi : d ≤ 41)
    (hLive : lamStartExact d 2 2031 2600 ≤ 5573316) (hReg : Regular d 2 1) : HasBook d 2 1 := by
  match d with
  | 0 => omega
  | 1 => exact False.elim (hReg (by decide))
  | 2 => exact False.elim (hReg (by decide))
  | 3 => exact False.elim (hReg (by decide))
  | 4 => exact False.elim (hReg (by decide))
  | 5 => exact False.elim (hReg (by decide))
  | 6 => exact False.elim (hReg (by decide))
  | 7 => exact False.elim (hReg (by decide))
  | 8 => exact False.elim (hReg (by decide))
  | 9 => exact False.elim (hReg (by decide))
  | 10 => exact False.elim (hReg (by decide))
  | 11 => exact False.elim (hReg (by decide))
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

end R2H1

end Koala7000.Anchor25QCert.RegularTail7040

end BundlePiece1

section BundlePiece2

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularTail7040

namespace R3H1

namespace p2
private def book : Nat → BankSpec
  | 0 => ⟨269, 73, 36, 3200000, 2342⟩
  | 1 => ⟨239, 75, 34, 3200000, 2342⟩
  | 2 => ⟨239, 75, 34, 3200000, 269450⟩
  | 3 => ⟨239, 75, 34, 3200000, 269681⟩
  | _ => ⟨269, 73, 36, 3200000, 2342⟩
private def bonds : List AQInterval := [⟨0, 225, 11, 262139, 539939, 39372388689, 37933813137, 0⟩, ⟨1, 202, 10, 539940, 718835, 12718089105, 11957885715, 0⟩, ⟨2, 168, 7, 718836, 925206, 83406976145, 82990157905, 0⟩, ⟨3, 135, 1, 925207, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_36, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_36)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_36, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_36)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_36.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (328301, 49983300, 15593243, 9139861878)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (328301, 49983300, 15593243, 9139861878)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_269_73_36.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_70_35, tailRank_70_35)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | _ => (baseRank_70_35, tailRank_70_35)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => rank_eq_70_35.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (301968, 45457308, 13763190, 8241625260)
  | 1 => (274720, 37343220, 12788590, 6041688140)
  | 2 => (274720, 37343220, 12788590, 6041688140)
  | 3 => (274720, 37343220, 12788590, 6041688140)
  | _ => (301968, 45457308, 13763190, 8241625260)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 2) (b.w - 3) (b.u - 1)
  | 0, _ => groupStats_267_70_35.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_237_72_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_237_72_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_237_72_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2031 2600 5573316 (323, 109, 54, 4200000) 2 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 2 3 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p2

namespace p3
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 2329⟩
  | 1 => ⟨239, 75, 34, 3200000, 2329⟩
  | 2 => ⟨239, 75, 34, 3200000, 269437⟩
  | 3 => ⟨239, 75, 34, 3200000, 269521⟩
  | 4 => ⟨239, 75, 34, 3200000, 269468⟩
  | _ => ⟨300, 93, 43, 3200000, 2329⟩
private def bonds : List AQInterval := [⟨0, 256, 14, 393210, 650424, 2209604628, 0, 0⟩, ⟨1, 196, 9, 650425, 806392, 63982313196, 63304713993, 0⟩, ⟨2, 172, 7, 806393, 999984, 90958934985, 90524839305, 0⟩, ⟨3, 148, 2, 999985, 2225910, 312575706000, 312420209040, 0⟩, ⟨4, 164, 2, 2225911, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_90_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_90_42)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_90_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_90_42)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_90_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (533071, 90782202, 31086076, 18397738254)
  | 1 => (273360, 37020900, 12723735, 5965298300)
  | 2 => (273360, 37020900, 12723735, 5965298300)
  | 3 => (273360, 37020900, 12723735, 5965298300)
  | 4 => (273360, 37020900, 12723735, 5965298300)
  | _ => (533071, 90782202, 31086076, 18397738254)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 3) (b.w - 3) (b.u - 1)
  | 0, _ => groupStats_297_90_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_236_72_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_236_72_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_236_72_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_236_72_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 2031 2600 5573316 (323, 109, 54, 4200000) 3 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 3 3 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p3

namespace p4
private def book : Nat → BankSpec
  | 0 => ⟨269, 73, 36, 3200000, 2342⟩
  | 1 => ⟨239, 75, 34, 3200000, 2329⟩
  | 2 => ⟨239, 75, 34, 3200000, 269463⟩
  | 3 => ⟨239, 75, 34, 3200000, 269450⟩
  | 4 => ⟨239, 75, 34, 3200000, 269705⟩
  | _ => ⟨269, 73, 36, 3200000, 2342⟩
private def bonds : List AQInterval := [⟨0, 232, 10, 524281, 738623, 32399916990, 31092541998, 0⟩, ⟨1, 200, 9, 738624, 886834, 14478379325, 13833174925, 0⟩, ⟨2, 174, 7, 886835, 1046833, 94734914405, 94292180005, 0⟩, ⟨3, 175, 6, 1046834, 1289577, 113343073900, 112961350460, 0⟩, ⟨4, 136, 1, 1289578, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_36, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_36)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_36, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_36)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_36.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (328301, 49983300, 15593243, 9139861878)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (328301, 49983300, 15593243, 9139861878)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_269_73_36.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_70_35, tailRank_70_35)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | _ => (baseRank_70_35, tailRank_70_35)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => rank_eq_70_35.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (299376, 44766540, 13642650, 8057534940)
  | 1 => (272000, 36699940, 12658880, 5889551740)
  | 2 => (272000, 36699940, 12658880, 5889551740)
  | 3 => (272000, 36699940, 12658880, 5889551740)
  | 4 => (272000, 36699940, 12658880, 5889551740)
  | _ => (299376, 44766540, 13642650, 8057534940)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 4) (b.w - 3) (b.u - 1)
  | 0, _ => groupStats_265_70_35.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_235_72_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_235_72_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_235_72_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_235_72_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 2031 2600 5573316 (323, 109, 54, 4200000) 4 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 4 3 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p4

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 2306⟩
  | 1 => ⟨239, 75, 34, 3200000, 2297⟩
  | 2 => ⟨239, 75, 34, 3200000, 269435⟩
  | 3 => ⟨239, 75, 34, 3200000, 269722⟩
  | _ => ⟨323, 109, 54, 4200000, 2306⟩
private def bonds : List AQInterval := [⟨0, 316, 10, 1572849, 1788570, 2329752141, 166731386, 0⟩, ⟨1, 221, 6, 1788571, 2124021, 40766879864, 40317128092, 0⟩, ⟨2, 188, 4, 2124022, 2673155, 91519382600, 91262920600, 0⟩, ⟨3, 143, 1, 2673156, 5573316, 252847865495, 252763098055, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_106_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_106_53)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_106_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_106_53)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_106_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (755244, 136746063, 51830343, 29164139991)
  | 1 => (261120, 34181220, 12140040, 5306410940)
  | 2 => (261120, 34181220, 12140040, 5306410940)
  | 3 => (261120, 34181220, 12140040, 5306410940)
  | _ => (755244, 136746063, 51830343, 29164139991)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 3) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_311_106_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_227_72_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_227_72_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_227_72_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2031 2600 5573316 (323, 109, 54, 4200000) 12 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 3 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 269108⟩
  | 3 => ⟨239, 75, 34, 3200000, 269106⟩
  | 4 => ⟨239, 75, 34, 3200000, 269288⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 315, 9, 1703920, 1878176, 79173537741, 77235736674, 0⟩, ⟨1, 235, 6, 1878177, 2047685, 28187609604, 27711525219, 0⟩, ⟨2, 212, 5, 2047686, 2255199, 43439136375, 43090887975, 0⟩, ⟨1, 248, 6, 2255200, 2511618, 0, 0, 0⟩, ⟨3, 211, 4, 2511619, 2866420, 58623317920, 58345259120, 0⟩, ⟨4, 163, 1, 2866421, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_106_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_106_53)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_106_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_106_53)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_106_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (752328, 135839187, 51624756, 28882101555)
  | 1 => (259760, 33872500, 12075185, 5236331500)
  | 2 => (259760, 33872500, 12075185, 5236331500)
  | 3 => (259760, 33872500, 12075185, 5236331500)
  | 4 => (259760, 33872500, 12075185, 5236331500)
  | _ => (752328, 135839187, 51624756, 28882101555)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 3) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_310_106_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_226_72_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_226_72_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_226_72_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_226_72_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 2031 2600 5573316 (323, 109, 54, 4200000) 13 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 3 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 269082⟩
  | 3 => ⟨239, 75, 34, 3200000, 269134⟩
  | 4 => ⟨239, 75, 34, 3200000, 269071⟩
  | 5 => ⟨239, 75, 34, 3200000, 269059⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 311, 8, 1834991, 1992854, 171851338717, 170143364920, 0⟩, ⟨1, 238, 6, 1992855, 2186689, 0, 0, 0⟩, ⟨2, 217, 5, 2186690, 2431780, 17327136375, 16982127495, 0⟩, ⟨3, 208, 4, 2431781, 2711780, 83327312040, 83043854040, 0⟩, ⟨4, 217, 4, 2711781, 3137878, 42751306160, 42470547760, 0⟩, ⟨5, 192, 2, 3137879, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_106_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_106_53)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | 5 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_106_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_106_53)
private theorem hpT : ∀ i, decide (i < 6) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_106_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | 5, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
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
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_309_106_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_225_72_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_225_72_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_225_72_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_225_72_33.symm
  | 5, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_225_72_33.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 6 book 2031 2600 5573316 (323, 109, 54, 4200000) 14 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 6)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 3 1 :=
  ⟨6, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 269089⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 269083⟩
  | 4 => ⟨239, 75, 34, 3200000, 269156⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 316, 8, 1966062, 2196491, 20578679871, 17940463509, 0⟩, ⟨1, 217, 5, 2196492, 2427457, 17327136375, 16982127495, 0⟩, ⟨2, 250, 6, 2427458, 2690112, 0, 0, 0⟩, ⟨3, 216, 4, 2690113, 3094066, 39807312040, 39529253240, 0⟩, ⟨4, 170, 1, 3094067, 5573316, 322735830215, 322628386135, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_106_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_106_53)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_106_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_106_53)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_106_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (746496, 134034183, 51213582, 28323451359)
  | 1 => (257040, 33259140, 11945475, 5098018140)
  | 2 => (257040, 33259140, 11945475, 5098018140)
  | 3 => (257040, 33259140, 11945475, 5098018140)
  | 4 => (257040, 33259140, 11945475, 5098018140)
  | _ => (746496, 134034183, 51213582, 28323451359)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 3) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_308_106_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_224_72_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_224_72_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_224_72_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_224_72_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 2031 2600 5573316 (323, 109, 54, 4200000) 15 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 3 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 23886⟩
  | 2 => ⟨239, 75, 34, 3200000, 269119⟩
  | 3 => ⟨239, 75, 34, 3200000, 269068⟩
  | 4 => ⟨239, 75, 34, 3200000, 269202⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 323, 8, 2097133, 2299202, 78634271094, 75990567095, 0⟩, ⟨1, 244, 6, 2299203, 2536452, 0, 0, 0⟩, ⟨2, 211, 4, 2536453, 2840388, 58623317920, 58345259120, 0⟩, ⟨3, 220, 4, 2840389, 3271779, 51583288520, 51294431320, 0⟩, ⟨4, 169, 1, 3271780, 5573316, 306031833155, 305927628595, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_106_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_106_53)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_106_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_106_53)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_106_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (743580, 133136055, 51007995, 28046827935)
  | 1 => (255680, 32954500, 11880620, 5029778780)
  | 2 => (255680, 32954500, 11880620, 5029778780)
  | 3 => (255680, 32954500, 11880620, 5029778780)
  | 4 => (255680, 32954500, 11880620, 5029778780)
  | _ => (743580, 133136055, 51007995, 28046827935)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 3) (b.u - 1)
  | 0, _ => groupStats_307_106_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_223_72_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_223_72_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_223_72_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_223_72_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 2031 2600 5573316 (323, 109, 54, 4200000) 16 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 16 3 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 269086⟩
  | 3 => ⟨239, 75, 34, 3200000, 269115⟩
  | 4 => ⟨239, 75, 34, 3200000, 269093⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 220, 5, 2228204, 2485312, 13138398639, 12818628240, 0⟩, ⟨1, 244, 5, 2485313, 2740682, 47374975449, 46962351117, 0⟩, ⟨2, 217, 4, 2740683, 3132477, 42751306160, 42470547760, 0⟩, ⟨3, 207, 3, 3132478, 3627748, 108751481825, 108532274305, 0⟩, ⟨4, 196, 2, 3627749, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_31)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_31)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (230256, 28116160, 10490000, 4050029200)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (230256, 28116160, 10490000, 4050029200)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_210_71_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_30)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_30)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_30.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (193440, 21830510, 8435100, 2896228010)
  | 1 => (254320, 32651220, 11815765, 4962147340)
  | 2 => (254320, 32651220, 11815765, 4962147340)
  | 3 => (254320, 32651220, 11815765, 4962147340)
  | 4 => (254320, 32651220, 11815765, 4962147340)
  | _ => (193440, 21830510, 8435100, 2896228010)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 3) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_193_68_30.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_222_72_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_222_72_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_222_72_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_222_72_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 2031 2600 5573316 (323, 109, 54, 4200000) 17 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 3 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 269109⟩
  | 2 => ⟨239, 75, 34, 3200000, 269050⟩
  | 3 => ⟨239, 75, 34, 3200000, 269085⟩
  | 4 => ⟨239, 75, 34, 3200000, 269161⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 321, 7, 2359275, 2650711, 80337088593, 78022757536, 0⟩, ⟨1, 214, 4, 2650712, 2983282, 67455300280, 67169142680, 0⟩, ⟨2, 224, 4, 2983283, 3411816, 29823288520, 29537130920, 0⟩, ⟨3, 213, 3, 3411817, 4074110, 73935481825, 73720593665, 0⟩, ⟨4, 198, 2, 4074111, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_106_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_106_53)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_106_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_106_53)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_106_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (737748, 131348547, 50596821, 27498955275)
  | 1 => (252960, 32349300, 11750910, 4895121100)
  | 2 => (252960, 32349300, 11750910, 4895121100)
  | 3 => (252960, 32349300, 11750910, 4895121100)
  | 4 => (252960, 32349300, 11750910, 4895121100)
  | _ => (737748, 131348547, 50596821, 27498955275)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 3) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_106_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_221_72_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_221_72_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_221_72_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_221_72_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 2031 2600 5573316 (323, 109, 54, 4200000) 18 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 18 3 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 269087⟩
  | 2 => ⟨239, 75, 34, 3200000, 269611⟩
  | 3 => ⟨239, 75, 34, 3200000, 269155⟩
  | 4 => ⟨239, 75, 34, 3200000, 269237⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 328, 7, 2490346, 2787381, 99895403465, 97579223681, 0⟩, ⟨1, 218, 4, 2787382, 3168568, 45695300280, 45411842280, 0⟩, ⟨2, 186, 3, 3168569, 3600156, 39535574435, 39361720195, 0⟩, ⟨3, 193, 2, 3600157, 4458351, 171455661900, 171300164940, 0⟩, ⟨4, 199, 2, 4458352, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_106_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_106_53)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_106_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_106_53)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_106_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (734832, 130459167, 50391234, 27227694375)
  | 1 => (251600, 32048740, 11686055, 4828697340)
  | 2 => (251600, 32048740, 11686055, 4828697340)
  | 3 => (251600, 32048740, 11686055, 4828697340)
  | 4 => (251600, 32048740, 11686055, 4828697340)
  | _ => (734832, 130459167, 50391234, 27227694375)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 3) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_304_106_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_220_72_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_220_72_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_220_72_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_220_72_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 2031 2600 5573316 (323, 109, 54, 4200000) 19 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 19 3 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 35673⟩
  | 1 => ⟨239, 75, 34, 3200000, 269043⟩
  | 2 => ⟨239, 75, 34, 3200000, 269120⟩
  | 3 => ⟨239, 75, 34, 3200000, 269106⟩
  | 4 => ⟨239, 75, 34, 3200000, 269369⟩
  | _ => ⟨239, 75, 34, 3200000, 35673⟩
private def bonds : List AQInterval := [⟨0, 240, 5, 2621417, 2925530, 0, 0, 0⟩, ⟨1, 223, 4, 2925531, 3324819, 26879294400, 26595836400, 0⟩, ⟨2, 210, 3, 3324820, 3859032, 91343481825, 91126433985, 0⟩, ⟨3, 198, 2, 3859033, 5063778, 169343653080, 169184916600, 0⟩, ⟨4, 200, 2, 5063779, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (250240, 31749540, 11621200, 4762873340)
  | 1 => (250240, 31749540, 11621200, 4762873340)
  | 2 => (250240, 31749540, 11621200, 4762873340)
  | 3 => (250240, 31749540, 11621200, 4762873340)
  | 4 => (250240, 31749540, 11621200, 4762873340)
  | _ => (250240, 31749540, 11621200, 4762873340)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 3) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_219_72_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_219_72_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_219_72_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_219_72_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_219_72_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 2031 2600 5573316 (323, 109, 54, 4200000) 20 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 3 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 3416⟩
  | 1 => ⟨239, 75, 34, 3200000, 269040⟩
  | 2 => ⟨239, 75, 34, 3200000, 269084⟩
  | 3 => ⟨239, 75, 34, 3200000, 269119⟩
  | _ => ⟨239, 75, 34, 3200000, 3416⟩
private def bonds : List AQInterval := [⟨0, 245, 5, 2752488, 3143530, 0, 0, 0⟩, ⟨1, 228, 4, 3143531, 3528560, 8063288520, 7779830520, 0⟩, ⟨2, 215, 3, 3528561, 4175930, 80527473005, 80308265485, 0⟩, ⟨3, 201, 2, 4175931, 5573316, 139583656020, 139429778820, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (248880, 31451700, 11556345, 4697646380)
  | 1 => (248880, 31451700, 11556345, 4697646380)
  | 2 => (248880, 31451700, 11556345, 4697646380)
  | 3 => (248880, 31451700, 11556345, 4697646380)
  | _ => (248880, 31451700, 11556345, 4697646380)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 3) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_218_72_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_218_72_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_218_72_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_218_72_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2031 2600 5573316 (323, 109, 54, 4200000) 21 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 3 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 16093⟩
  | 1 => ⟨239, 75, 34, 3200000, 269124⟩
  | 2 => ⟨239, 75, 34, 3200000, 269041⟩
  | 3 => ⟨239, 75, 34, 3200000, 269173⟩
  | _ => ⟨323, 109, 54, 4200000, 16093⟩
private def bonds : List AQInterval := [⟨0, 301, 6, 2883559, 3335946, 0, 0, 0⟩, ⟨1, 210, 3, 3335947, 3836332, 91343481825, 91126433985, 0⟩, ⟨2, 222, 3, 3836333, 4566203, 49007468595, 48790420755, 0⟩, ⟨3, 203, 2, 4566204, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_106_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_106_53)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_106_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_106_53)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_106_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (726084, 127808523, 49774473, 26424543411)
  | 1 => (247520, 31155220, 11491490, 4633013740)
  | 2 => (247520, 31155220, 11491490, 4633013740)
  | 3 => (247520, 31155220, 11491490, 4633013740)
  | _ => (726084, 127808523, 49774473, 26424543411)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 3) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_301_106_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_217_72_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_217_72_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_217_72_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2031 2600 5573316 (323, 109, 54, 4200000) 22 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 3 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 16037⟩
  | 1 => ⟨239, 75, 34, 3200000, 269089⟩
  | 2 => ⟨239, 75, 34, 3200000, 269161⟩
  | 3 => ⟨239, 75, 34, 3200000, 269220⟩
  | _ => ⟨239, 75, 34, 3200000, 16037⟩
private def bonds : List AQInterval := [⟨0, 228, 4, 3014630, 3481705, 41567265000, 41270312970, 0⟩, ⟨1, 214, 3, 3481706, 4071088, 77231477415, 77014429575, 0⟩, ⟨2, 198, 2, 4071089, 4840950, 148991658960, 148837781760, 0⟩, ⟨3, 204, 2, 4840951, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (246160, 30860100, 11426635, 4568972700)
  | 1 => (246160, 30860100, 11426635, 4568972700)
  | 2 => (246160, 30860100, 11426635, 4568972700)
  | 3 => (246160, 30860100, 11426635, 4568972700)
  | _ => (246160, 30860100, 11426635, 4568972700)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 3) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_216_72_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_216_72_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_216_72_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_216_72_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2031 2600 5573316 (323, 109, 54, 4200000) 23 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 3 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 53381⟩
  | 1 => ⟨239, 75, 34, 3200000, 269076⟩
  | 2 => ⟨239, 75, 34, 3200000, 269165⟩
  | 3 => ⟨239, 75, 34, 3200000, 269226⟩
  | _ => ⟨239, 75, 34, 3200000, 53381⟩
private def bonds : List AQInterval := [⟨0, 231, 4, 3145701, 3567341, 16882470880, 16590915668, 0⟩, ⟨1, 216, 3, 3567342, 4176481, 83823468595, 83602101395, 0⟩, ⟨2, 199, 2, 4176482, 4952775, 132287661900, 132137024220, 0⟩, ⟨3, 205, 2, 4952776, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (244800, 30566340, 11361780, 4505520540)
  | 1 => (244800, 30566340, 11361780, 4505520540)
  | 2 => (244800, 30566340, 11361780, 4505520540)
  | 3 => (244800, 30566340, 11361780, 4505520540)
  | _ => (244800, 30566340, 11361780, 4505520540)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 3) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_215_72_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_215_72_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_215_72_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_215_72_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2031 2600 5573316 (323, 109, 54, 4200000) 24 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 3 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 79915⟩
  | 1 => ⟨239, 75, 34, 3200000, 269072⟩
  | 2 => ⟨239, 75, 34, 3200000, 269161⟩
  | 3 => ⟨239, 75, 34, 3200000, 269215⟩
  | _ => ⟨239, 75, 34, 3200000, 79915⟩
private def bonds : List AQInterval := [⟨0, 234, 4, 3276772, 3618334, 0, 0, 0⟩, ⟨1, 217, 3, 3618335, 4250166, 59823477415, 59608589255, 0⟩, ⟨2, 200, 2, 4250167, 4997966, 135935658960, 135783401520, 0⟩, ⟨3, 206, 2, 4997967, 5573316, 76415664840, 76273125960, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (243440, 30273940, 11296925, 4442654540)
  | 1 => (243440, 30273940, 11296925, 4442654540)
  | 2 => (243440, 30273940, 11296925, 4442654540)
  | 3 => (243440, 30273940, 11296925, 4442654540)
  | _ => (243440, 30273940, 11296925, 4442654540)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 3) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_214_72_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_214_72_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_214_72_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_214_72_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2031 2600 5573316 (323, 109, 54, 4200000) 25 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 3 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p25

namespace p26
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 119705⟩
  | 1 => ⟨239, 75, 34, 3200000, 269042⟩
  | 2 => ⟨239, 75, 34, 3200000, 269090⟩
  | _ => ⟨239, 75, 34, 3200000, 119705⟩
private def bonds : List AQInterval := [⟨0, 238, 4, 3407843, 3896911, 0, 0, 0⟩, ⟨1, 223, 3, 3896912, 4603245, 52303464185, 52084256665, 0⟩, ⟨2, 207, 2, 4603246, 5573316, 120767650140, 120613772940, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (242080, 29982900, 11232070, 4380371980)
  | 1 => (242080, 29982900, 11232070, 4380371980)
  | 2 => (242080, 29982900, 11232070, 4380371980)
  | _ => (242080, 29982900, 11232070, 4380371980)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 26) (b.w - 3) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_213_72_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_213_72_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_213_72_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 26 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 26 3 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p26

namespace p27
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 79900⟩
  | 1 => ⟨239, 75, 34, 3200000, 269021⟩
  | 2 => ⟨239, 75, 34, 3200000, 269128⟩
  | _ => ⟨239, 75, 34, 3200000, 79900⟩
private def bonds : List AQInterval := [⟨0, 242, 4, 3538914, 4142636, 0, 0, 0⟩, ⟨1, 228, 3, 4142637, 4838907, 14191468595, 13978740115, 0⟩, ⟨2, 208, 2, 4838908, 5573316, 83711658960, 83565880560, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (240720, 29693220, 11167215, 4318670140)
  | 1 => (240720, 29693220, 11167215, 4318670140)
  | 2 => (240720, 29693220, 11167215, 4318670140)
  | _ => (240720, 29693220, 11167215, 4318670140)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 27) (b.w - 3) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_212_72_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_212_72_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_212_72_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 27 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 27 3 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p27

namespace p28
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 23903⟩
  | 1 => ⟨239, 75, 34, 3200000, 269010⟩
  | 2 => ⟨239, 75, 34, 3200000, 269168⟩
  | _ => ⟨239, 75, 34, 3200000, 23903⟩
private def bonds : List AQInterval := [⟨0, 220, 3, 3669985, 4352501, 69711464185, 69490096985, 0⟩, ⟨1, 232, 3, 4352502, 4995713, 79464185, 0, 0⟩, ⟨2, 208, 2, 4995714, 5573316, 83711658960, 83565880560, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (239360, 29404900, 11102360, 4257546300)
  | 1 => (239360, 29404900, 11102360, 4257546300)
  | 2 => (239360, 29404900, 11102360, 4257546300)
  | _ => (239360, 29404900, 11102360, 4257546300)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 28) (b.w - 3) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_211_72_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_211_72_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_211_72_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 28 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 28 3 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p28

namespace p29
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 79925⟩
  | 1 => ⟨239, 75, 34, 3200000, 269121⟩
  | 2 => ⟨239, 75, 34, 3200000, 269287⟩
  | _ => ⟨239, 75, 34, 3200000, 79925⟩
private def bonds : List AQInterval := [⟨0, 223, 3, 3801056, 4544675, 52303464185, 52084256665, 0⟩, ⟨1, 205, 2, 4544676, 5459887, 113471656020, 113321018340, 0⟩, ⟨2, 208, 2, 5459888, 5573316, 22655676600, 22524476040, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (238000, 29117940, 11037505, 4196997740)
  | 1 => (238000, 29117940, 11037505, 4196997740)
  | 2 => (238000, 29117940, 11037505, 4196997740)
  | _ => (238000, 29117940, 11037505, 4196997740)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 29) (b.w - 3) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_210_72_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_210_72_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_210_72_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 29 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 29 3 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p29

namespace p30
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 119723⟩
  | 1 => ⟨239, 75, 34, 3200000, 269119⟩
  | _ => ⟨239, 75, 34, 3200000, 119723⟩
private def bonds : List AQInterval := [⟨0, 226, 3, 3932127, 4714520, 62124250955, 61898572732, 0⟩, ⟨1, 207, 2, 4714521, 5573316, 100415656020, 100266638100, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (236640, 28832340, 10972650, 4137021740)
  | 1 => (236640, 28832340, 10972650, 4137021740)
  | _ => (236640, 28832340, 10972650, 4137021740)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 30) (b.w - 3) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_209_72_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_209_72_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 30 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 30 3 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p30

namespace p31
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 179401⟩
  | 1 => ⟨239, 75, 34, 3200000, 269086⟩
  | _ => ⟨239, 75, 34, 3200000, 179401⟩
private def bonds : List AQInterval := [⟨0, 230, 3, 4063198, 4855381, 47957846545, 47732175071, 0⟩, ⟨1, 210, 2, 4855382, 5573316, 91007653080, 90858635160, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (235280, 28548100, 10907795, 4077615580)
  | 1 => (235280, 28548100, 10907795, 4077615580)
  | _ => (235280, 28548100, 10907795, 4077615580)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 31) (b.w - 3) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_208_72_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_208_72_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 31 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 31 3 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 241, 3, 4194269, 4495024, 55551411349, 55310824982, 0⟩, ⟨0, 250, 3, 4495025, 4974509, 30639398255, 30396704215, 0⟩, ⟨0, 260, 3, 4974510, 5449089, 9068180955, 8821294992, 0⟩, ⟨0, 262, 3, 5449090, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (233920, 28265220, 10842940, 4018776540)
  | _ => (233920, 28265220, 10842940, 4018776540)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 32) (b.w - 3) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_207_72_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 32 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 32 3 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p32

namespace p33
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 246, 3, 4325340, 4717820, 44095402610, 43852768120, 0⟩, ⟨0, 257, 3, 4717821, 5215066, 25167380955, 24918497685, 0⟩, ⟨0, 261, 3, 5215067, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (232560, 27983700, 10778085, 3960501900)
  | _ => (232560, 27983700, 10778085, 3960501900)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 33) (b.w - 3) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_206_72_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 33 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 33 3 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p33

namespace p34
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 250, 3, 4456411, 4911763, 54725785260, 54474943986, 0⟩, ⟨0, 259, 3, 4911764, 5396032, 4818585260, 4573935598, 0⟩, ⟨0, 262, 3, 5396033, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (231200, 27703540, 10713230, 3902788940)
  | _ => (231200, 27703540, 10713230, 3902788940)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 34) (b.w - 3) (b.u - 1)
  | 0, _ => groupStats_205_72_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 34 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 34 3 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p34

namespace p35
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 254, 3, 4587482, 5084610, 40008980955, 39758256399, 0⟩, ⟨0, 257, 3, 5084611, 5492179, 0, 0, 0⟩, ⟨0, 262, 3, 5492180, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (229840, 27424740, 10648375, 3845634940)
  | _ => (229840, 27424740, 10648375, 3845634940)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 35) (b.w - 3) (b.u - 1)
  | 0, _ => groupStats_204_72_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 35 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 35 3 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p35

namespace p36
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 258, 3, 4718553, 5226154, 25247376665, 24996780340, 0⟩, ⟨0, 261, 3, 5226155, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (228480, 27147300, 10583520, 3789037180)
  | _ => (228480, 27147300, 10583520, 3789037180)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 36) (b.w - 3) (b.u - 1)
  | 0, _ => groupStats_203_72_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 36 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 36 3 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p36

namespace p37
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 259, 3, 4849624, 5353817, 2501785260, 2257423026, 0⟩, ⟨0, 264, 3, 5353818, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (227120, 26871220, 10518665, 3732992940)
  | _ => (227120, 26871220, 10518665, 3732992940)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 37) (b.w - 3) (b.u - 1)
  | 0, _ => groupStats_202_72_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 37 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 37 3 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p37

namespace p38
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 262, 3, 4980695, 5417469, 9212172391, 8961868655, 0⟩, ⟨0, 263, 3, 5417470, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (225760, 26596500, 10453810, 3677499500)
  | _ => (225760, 26596500, 10453810, 3677499500)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 38) (b.w - 3) (b.u - 1)
  | 0, _ => groupStats_201_72_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 38 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 38 3 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p38

namespace p39
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 264, 3, 5111766, 5423173, 0, 0, 0⟩, ⟨0, 263, 3, 5423174, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (224400, 26323140, 10388955, 3622554140)
  | _ => (224400, 26323140, 10388955, 3622554140)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 39) (b.w - 3) (b.u - 1)
  | 0, _ => groupStats_200_72_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 39 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 39 3 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p39

namespace p40
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 259, 3, 5242837, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (223040, 26051140, 10324100, 3568154140)
  | _ => (223040, 26051140, 10324100, 3568154140)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 40) (b.w - 3) (b.u - 1)
  | 0, _ => groupStats_199_72_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 40 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 40 3 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p40

namespace p41
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 263, 3, 5373908, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (221680, 25780500, 10259245, 3514296780)
  | _ => (221680, 25780500, 10259245, 3514296780)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 41) (b.w - 3) (b.u - 1)
  | 0, _ => groupStats_198_72_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 41 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 41 3 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p41

theorem choose (d : Nat) (hd : 3 - 1 ≤ d) (hdHi : d ≤ 41)
    (hLive : lamStartExact d 3 2031 2600 ≤ 5573316) (hReg : Regular d 3 1) : HasBook d 3 1 := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => exact p2.offer
  | 3 => exact p3.offer
  | 4 => exact p4.offer
  | 5 => exact False.elim (hReg (by decide))
  | 6 => exact False.elim (hReg (by decide))
  | 7 => exact False.elim (hReg (by decide))
  | 8 => exact False.elim (hReg (by decide))
  | 9 => exact False.elim (hReg (by decide))
  | 10 => exact False.elim (hReg (by decide))
  | 11 => exact False.elim (hReg (by decide))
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

end R3H1

end Koala7000.Anchor25QCert.RegularTail7040

end BundlePiece2

section BundlePiece3

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularTail7040

namespace R4H1

namespace p3
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 268862⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 242, 10, 390609, 653534, 7035122160, 5097222240, 0⟩, ⟨1, 198, 8, 653535, 794106, 17380836150, 16757831196, 0⟩, ⟨1, 205, 8, 794107, 941689, 0, 0, 0⟩, ⟨1, 206, 8, 941690, 1106814, 0, 0, 0⟩, ⟨2, 215, 8, 1106815, 1310637, 0, 0, 0⟩, ⟨1, 190, 2, 1310638, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_84_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_84_42)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_84_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_84_42)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_84_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (443760, 71382494, 24208828, 13680636362)
  | 1 => (267189, 36123113, 12279423, 5817447311)
  | 2 => (267189, 36123113, 12279423, 5817447311)
  | _ => (443760, 71382494, 24208828, 13680636362)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 3) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_281_84_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_236_71_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_236_71_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 3 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 3 4 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p3

namespace p4
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1001⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 268874⟩
  | _ => ⟨300, 93, 43, 3200000, 1001⟩
private def bonds : List AQInterval := [⟨0, 259, 10, 521680, 769916, 69690289020, 67414383300, 0⟩, ⟨1, 205, 8, 769917, 931341, 0, 0, 0⟩, ⟨2, 211, 8, 931342, 1074454, 0, 0, 0⟩, ⟨3, 213, 8, 1074455, 1260090, 0, 0, 0⟩, ⟨1, 213, 7, 1260091, 1464725, 0, 0, 0⟩, ⟨1, 192, 2, 1464726, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_89_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_89_42)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_89_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_89_42)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_89_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (521160, 88370504, 30077898, 17843330912)
  | 1 => (265863, 35810177, 12217016, 5743594415)
  | 2 => (265863, 35810177, 12217016, 5743594415)
  | 3 => (265863, 35810177, 12217016, 5743594415)
  | _ => (521160, 88370504, 30077898, 17843330912)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 4) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_296_89_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_235_71_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_235_71_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_235_71_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2031 2600 5573316 (323, 109, 54, 4200000) 4 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 4 4 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p4

namespace p5
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 250, 9, 652751, 895662, 21123609944, 19376563804, 0⟩, ⟨1, 201, 7, 895663, 1027161, 8901108606, 8387320734, 0⟩, ⟨2, 210, 7, 1027162, 1181279, 18853016310, 18301352256, 0⟩, ⟨2, 218, 7, 1181280, 1349509, 0, 0, 0⟩, ⟨2, 217, 7, 1349510, 1563063, 0, 0, 0⟩, ⟨2, 169, 1, 1563064, 5573316, 411964618455, 411841435707, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_84_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_84_42)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_84_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_84_42)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_84_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (440062, 70345205, 24002342, 13389675873)
  | 1 => (264537, 35498567, 12154609, 5670366065)
  | 2 => (264537, 35498567, 12154609, 5670366065)
  | _ => (440062, 70345205, 24002342, 13389675873)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 5) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_279_84_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_234_71_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_234_71_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 5 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 5 4 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p5

namespace p6
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 2329⟩
  | 1 => ⟨239, 75, 34, 3200000, 2346⟩
  | 2 => ⟨239, 75, 34, 3200000, 2280⟩
  | 3 => ⟨239, 75, 34, 3200000, 269471⟩
  | 4 => ⟨239, 75, 34, 3200000, 2251⟩
  | _ => ⟨300, 93, 43, 3200000, 2329⟩
private def bonds : List AQInterval := [⟨0, 264, 9, 783822, 1098039, 89670018279, 88236949911, 0⟩, ⟨1, 214, 7, 1098040, 1325106, 0, 0, 0⟩, ⟨2, 195, 5, 1325107, 1610079, 93647114325, 93283883145, 0⟩, ⟨3, 166, 3, 1610080, 2249415, 185769143565, 185564891829, 0⟩, ⟨4, 173, 2, 2249416, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_89_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_89_42)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_89_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_89_42)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_89_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (517032, 87150680, 29834002, 17482871888)
  | 1 => (263211, 35188283, 12092202, 5597759609)
  | 2 => (263211, 35188283, 12092202, 5597759609)
  | 3 => (263211, 35188283, 12092202, 5597759609)
  | 4 => (263211, 35188283, 12092202, 5597759609)
  | _ => (517032, 87150680, 29834002, 17482871888)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 6) (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_294_89_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_233_71_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_233_71_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_233_71_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_233_71_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 2031 2600 5573316 (323, 109, 54, 4200000) 6 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 6 4 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p6

namespace p7
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 2342⟩
  | 1 => ⟨239, 75, 34, 3200000, 2353⟩
  | 2 => ⟨239, 75, 34, 3200000, 2280⟩
  | 3 => ⟨239, 75, 34, 3200000, 269449⟩
  | 4 => ⟨239, 75, 34, 3200000, 2257⟩
  | _ => ⟨300, 93, 43, 3200000, 2342⟩
private def bonds : List AQInterval := [⟨0, 266, 9, 914893, 1208961, 12082957341, 10714722249, 0⟩, ⟨1, 221, 7, 1208962, 1418785, 0, 0, 0⟩, ⟨2, 198, 5, 1418786, 1703162, 99464692275, 99091985499, 0⟩, ⟨3, 178, 4, 1703163, 2174234, 88079394360, 87828027855, 0⟩, ⟨4, 174, 2, 2174235, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_89_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_89_42)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_89_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_89_42)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_89_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (514968, 86543864, 29712054, 17304467984)
  | 1 => (261885, 34879325, 12029795, 5525772395)
  | 2 => (261885, 34879325, 12029795, 5525772395)
  | 3 => (261885, 34879325, 12029795, 5525772395)
  | 4 => (261885, 34879325, 12029795, 5525772395)
  | _ => (514968, 86543864, 29712054, 17304467984)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 7) (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_293_89_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_232_71_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_232_71_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_232_71_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_232_71_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 2031 2600 5573316 (323, 109, 54, 4200000) 7 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 7 4 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p7

namespace p8
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1744⟩
  | 1 => ⟨239, 75, 34, 3200000, 2353⟩
  | 2 => ⟨239, 75, 34, 3200000, 269444⟩
  | 3 => ⟨239, 75, 34, 3200000, 269438⟩
  | 4 => ⟨239, 75, 34, 3200000, 269755⟩
  | _ => ⟨284, 88, 43, 2000000, 1744⟩
private def bonds : List AQInterval := [⟨0, 260, 8, 1045964, 1297430, 16722097728, 15169575633, 0⟩, ⟨1, 207, 6, 1297431, 1497842, 21435697500, 20995345497, 0⟩, ⟨2, 182, 5, 1497843, 1771120, 33282446625, 32979227553, 0⟩, ⟨3, 180, 4, 1771121, 2216456, 92879382600, 92622751875, 0⟩, ⟨4, 139, 1, 2216457, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_84_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_84_42)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_84_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_84_42)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_84_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (434515, 68803139, 23692613, 12960977827)
  | 1 => (260559, 34571693, 11967388, 5454401771)
  | 2 => (260559, 34571693, 11967388, 5454401771)
  | 3 => (260559, 34571693, 11967388, 5454401771)
  | 4 => (260559, 34571693, 11967388, 5454401771)
  | _ => (434515, 68803139, 23692613, 12960977827)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 8) (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_276_84_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_231_71_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_231_71_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_231_71_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_231_71_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 2031 2600 5573316 (323, 109, 54, 4200000) 8 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 8 4 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p8

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 3200000, 963⟩
  | 1 => ⟨239, 75, 34, 3200000, 2353⟩
  | 2 => ⟨239, 75, 34, 3200000, 2257⟩
  | 3 => ⟨239, 75, 34, 3200000, 269470⟩
  | 4 => ⟨239, 75, 34, 3200000, 2306⟩
  | _ => ⟨274, 79, 36, 3200000, 963⟩
private def bonds : List AQInterval := [⟨0, 249, 7, 1177035, 1350655, 45981316242, 44910159426, 0⟩, ⟨1, 209, 6, 1350656, 1518345, 24405279864, 23957557953, 0⟩, ⟨2, 208, 5, 1518346, 1744263, 83733455535, 83348114631, 0⟩, ⟨3, 178, 4, 1744264, 2124558, 88079394360, 87828027855, 0⟩, ⟨4, 185, 2, 2124559, 3548755, 294268432500, 294086027277, 0⟩, ⟨4, 236, 3, 3548756, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_79_36, tailRank_79_36)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_79_36, tailRank_79_36)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_79_36.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_274_79_36.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.TailLow7040.baseRank_75_35, Koala7000.Anchor25QCert.TailLow7040.tailRank_75_35)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | _ => (Koala7000.Anchor25QCert.TailLow7040.baseRank_75_35, Koala7000.Anchor25QCert.TailLow7040.tailRank_75_35)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.TailLow7040.rank_eq_75_35.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (337266, 50828520, 16408260, 9169370790)
  | 1 => (259233, 34265387, 11904981, 5383645085)
  | 2 => (259233, 34265387, 11904981, 5383645085)
  | 3 => (259233, 34265387, 11904981, 5383645085)
  | 4 => (259233, 34265387, 11904981, 5383645085)
  | _ => (337266, 50828520, 16408260, 9169370790)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_265_75_35.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_230_71_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_230_71_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_230_71_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_230_71_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 2031 2600 5573316 (323, 109, 54, 4200000) 9 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 9 4 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 837⟩
  | 1 => ⟨239, 75, 34, 3200000, 2351⟩
  | 2 => ⟨239, 75, 34, 3200000, 2285⟩
  | 3 => ⟨239, 75, 34, 3200000, 269455⟩
  | 4 => ⟨239, 75, 34, 3200000, 269563⟩
  | _ => ⟨323, 109, 54, 4200000, 837⟩
private def bonds : List AQInterval := [⟨0, 307, 9, 1308106, 1496437, 42377068011, 40335662251, 0⟩, ⟨1, 220, 6, 1496438, 1647085, 2290035864, 1827589620, 0⟩, ⟨2, 204, 5, 1647086, 1892847, 40789521675, 40435766091, 0⟩, ⟨3, 182, 4, 1892848, 2338352, 66863394360, 66614659965, 0⟩, ⟨4, 135, 0, 2338353, 5573316, 367036800000, 366991264497, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_105_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_105_53)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_105_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_105_53)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_105_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (748413, 136090008, 50899239, 29188978002)
  | 1 => (257907, 33960407, 11842574, 5313499685)
  | 2 => (257907, 33960407, 11842574, 5313499685)
  | 3 => (257907, 33960407, 11842574, 5313499685)
  | 4 => (257907, 33960407, 11842574, 5313499685)
  | _ => (748413, 136090008, 50899239, 29188978002)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_313_105_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_229_71_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_229_71_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_229_71_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_229_71_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 2031 2600 5573316 (323, 109, 54, 4200000) 10 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 4 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨306, 99, 47, 3200000, 2405⟩
  | 1 => ⟨305, 100, 47, 3200000, 674⟩
  | 2 => ⟨239, 75, 34, 3200000, 1715⟩
  | 3 => ⟨239, 75, 34, 3200000, 2285⟩
  | 4 => ⟨239, 75, 34, 3200000, 269431⟩
  | 5 => ⟨239, 75, 34, 3200000, 2306⟩
  | _ => ⟨306, 99, 47, 3200000, 2405⟩
private def bonds : List AQInterval := [⟨0, 290, 8, 1439177, 1455206, 2729281194, 1331976174, 0⟩, ⟨1, 290, 8, 1455207, 1609198, 14319625959, 12898954710, 0⟩, ⟨2, 219, 6, 1609199, 1748728, 690044646, 231283356, 0⟩, ⟨3, 207, 5, 1748729, 1981449, 46607099625, 46243868445, 0⟩, ⟨4, 185, 4, 1981450, 2439389, 43247400240, 43003930065, 0⟩, ⟨5, 189, 2, 2439390, 3930425, 268809232500, 268629985809, 0⟩, ⟨5, 239, 3, 3930426, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_99_47, tailRank_99_47)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 5 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_99_47, tailRank_99_47)
private theorem hyT : ∀ i, i < 6 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_99_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 5, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 6, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (655080, 115898704, 41993128, 24263804072)
  | 1 => (663552, 117216936, 42927440, 24474067704)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | 5 => (297675, 40970615, 14411530, 6693128785)
  | _ => (655080, 115898704, 41993128, 24263804072)
private theorem hyS : ∀ i, i < 6 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_306_99_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 5, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 6, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_95_46, Koala7000.Anchor25QCert.UpperLow7040.tailRank_95_46)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_96_46, Koala7000.Anchor25QCert.UpperLow7040.tailRank_96_46)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | 5 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_95_46, Koala7000.Anchor25QCert.UpperLow7040.tailRank_95_46)
private theorem hpT : ∀ i, decide (i < 6) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_95_46.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_96_46.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | 5, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (583975, 99544825, 35950394, 20087754175)
  | 1 => (592059, 100761890, 36803679, 20276806270)
  | 2 => (256581, 33656753, 11780167, 5243962919)
  | 3 => (256581, 33656753, 11780167, 5243962919)
  | 4 => (256581, 33656753, 11780167, 5243962919)
  | 5 => (256581, 33656753, 11780167, 5243962919)
  | _ => (583975, 99544825, 35950394, 20087754175)
private theorem hpS : ∀ i, decide (i < 6) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_295_95_46.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_294_96_46.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_228_71_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_228_71_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_228_71_33.symm
  | 5, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_228_71_33.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 6 book 2031 2600 5573316 (323, 109, 54, 4200000) 11 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 6)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 4 1 :=
  ⟨6, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | 1 => ⟨323, 109, 54, 4200000, 1715⟩
  | 2 => ⟨239, 75, 34, 3200000, 2297⟩
  | 3 => ⟨239, 75, 34, 3200000, 269438⟩
  | 4 => ⟨239, 75, 34, 3200000, 2306⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 293, 8, 1570248, 1700777, 0, 0, 0⟩, ⟨1, 312, 8, 1700778, 1821147, 44855721421, 43073485201, 0⟩, ⟨2, 209, 5, 1821148, 2083369, 15330321675, 14979724623, 0⟩, ⟨3, 187, 4, 2083370, 2560739, 48047388480, 47798654085, 0⟩, ⟨4, 189, 2, 2560740, 3898272, 249436438380, 249261929487, 0⟩, ⟨4, 241, 3, 3898273, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_96_46, Koala7000.Anchor25QCert.UpperLow7040.tailRank_96_46)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_105_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_105_53)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_96_46, Koala7000.Anchor25QCert.UpperLow7040.tailRank_96_46)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_96_46.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_105_53.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (589662, 100057172, 36650788, 20069619178)
  | 1 => (742689, 134301258, 50499513, 28629992196)
  | 2 => (255255, 33354425, 11717760, 5175032135)
  | 3 => (255255, 33354425, 11717760, 5175032135)
  | 4 => (255255, 33354425, 11717760, 5175032135)
  | _ => (589662, 100057172, 36650788, 20069619178)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_293_96_46.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_311_105_53.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_227_71_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_227_71_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_227_71_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 2031 2600 5573316 (323, 109, 54, 4200000) 12 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 4 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨323, 109, 54, 4200000, 7380⟩
  | 2 => ⟨239, 75, 34, 3200000, 2297⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 313, 8, 1701319, 1811265, 46061097555, 44269272594, 0⟩, ⟨1, 295, 7, 1811266, 1973955, 122842189015, 121397016117, 0⟩, ⟨2, 215, 5, 1973956, 2316943, 0, 0, 0⟩, ⟨2, 212, 4, 2316944, 2867650, 77231265000, 76929888405, 0⟩, ⟨2, 167, 1, 2867651, 5573316, 306249433155, 306145201599, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_105_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_105_53)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_105_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_105_53)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_105_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_105_53)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_105_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_105_53.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (739827, 133411176, 50299650, 28353176694)
  | 1 => (739827, 133411176, 50299650, 28353176694)
  | 2 => (253929, 33053423, 11655353, 5106704681)
  | _ => (739827, 133411176, 50299650, 28353176694)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_310_105_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_310_105_53.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_226_71_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 13 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 4 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 269087⟩
  | 3 => ⟨239, 75, 34, 3200000, 268794⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 294, 7, 1832390, 2054025, 42736099346, 41499837376, 0⟩, ⟨1, 230, 5, 2054026, 2268171, 21106204361, 20708317066, 0⟩, ⟨1, 235, 5, 2268172, 2518667, 0, 0, 0⟩, ⟨2, 212, 4, 2518668, 2847758, 15599312040, 15324256545, 0⟩, ⟨3, 248, 5, 2847759, 3274268, 0, 0, 0⟩, ⟨1, 202, 2, 3274269, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_96_46, Koala7000.Anchor25QCert.UpperLow7040.tailRank_96_46)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_96_46, Koala7000.Anchor25QCert.UpperLow7040.tailRank_96_46)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_96_46.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (584868, 98654927, 36345006, 19659461317)
  | 1 => (252603, 32753747, 11592946, 5038977905)
  | 2 => (252603, 32753747, 11592946, 5038977905)
  | 3 => (252603, 32753747, 11592946, 5038977905)
  | _ => (584868, 98654927, 36345006, 19659461317)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_291_96_46.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_225_71_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_225_71_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_225_71_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2031 2600 5573316 (323, 109, 54, 4200000) 14 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 4 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 2488⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 269615⟩
  | 3 => ⟨239, 75, 34, 3200000, 269091⟩
  | 4 => ⟨239, 75, 34, 3200000, 269092⟩
  | _ => ⟨323, 109, 54, 4200000, 2488⟩
private def bonds : List AQInterval := [⟨0, 307, 7, 1963461, 2238250, 186190533655, 184637994886, 0⟩, ⟨1, 234, 5, 2238251, 2453234, 0, 0, 0⟩, ⟨1, 243, 5, 2453235, 2762876, 0, 0, 0⟩, ⟨2, 179, 3, 2762877, 3130424, 44073178845, 43900512429, 0⟩, ⟨3, 208, 3, 3130425, 3712694, 75925877415, 75708991551, 0⟩, ⟨4, 197, 2, 3712695, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_105_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_105_53)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_105_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_105_53)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_105_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (734103, 131639598, 49899924, 27804871872)
  | 1 => (251277, 32455397, 11530539, 4971849155)
  | 2 => (251277, 32455397, 11530539, 4971849155)
  | 3 => (251277, 32455397, 11530539, 4971849155)
  | 4 => (251277, 32455397, 11530539, 4971849155)
  | _ => (734103, 131639598, 49899924, 27804871872)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_308_105_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_224_71_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_224_71_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_224_71_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_224_71_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 2031 2600 5573316 (323, 109, 54, 4200000) 15 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 4 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 79867⟩
  | 3 => ⟨239, 75, 34, 3200000, 269078⟩
  | 4 => ⟨239, 75, 34, 3200000, 269068⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 311, 7, 2094532, 2292357, 74352996991, 72836173930, 0⟩, ⟨1, 236, 5, 2292358, 2527491, 0, 0, 0⟩, ⟨1, 240, 5, 2527492, 2834176, 0, 0, 0⟩, ⟨2, 247, 5, 2834177, 3216290, 0, 0, 0⟩, ⟨3, 210, 3, 3216291, 3798955, 81647468595, 81426371355, 0⟩, ⟨4, 199, 2, 3798956, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_105_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_105_53)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_105_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_105_53)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_105_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (731241, 130758102, 49700061, 27533371104)
  | 1 => (249951, 32158373, 11468132, 4905315779)
  | 2 => (249951, 32158373, 11468132, 4905315779)
  | 3 => (249951, 32158373, 11468132, 4905315779)
  | 4 => (249951, 32158373, 11468132, 4905315779)
  | _ => (731241, 130758102, 49700061, 27533371104)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_307_105_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_223_71_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_223_71_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_223_71_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_223_71_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 2031 2600 5573316 (323, 109, 54, 4200000) 16 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 16 4 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 10788⟩
  | 2 => ⟨239, 75, 34, 3200000, 7297⟩
  | 3 => ⟨239, 75, 34, 3200000, 53381⟩
  | 4 => ⟨239, 75, 34, 3200000, 269067⟩
  | 5 => ⟨239, 75, 34, 3200000, 269093⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 324, 7, 2225603, 2387608, 9223470760, 7662690271, 0⟩, ⟨1, 235, 5, 2387609, 2662062, 0, 0, 0⟩, ⟨2, 242, 5, 2662063, 2949763, 0, 0, 0⟩, ⟨3, 243, 5, 2949764, 3364981, 0, 0, 0⟩, ⟨4, 213, 3, 3364982, 3985621, 64674668595, 64455677043, 0⟩, ⟨5, 200, 2, 3985622, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_105_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_105_53)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | 5 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_105_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_105_53)
private theorem hpT : ∀ i, decide (i < 6) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_105_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | 5, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (728379, 129879468, 49500198, 27263630466)
  | 1 => (248625, 31862675, 11405725, 4839375125)
  | 2 => (248625, 31862675, 11405725, 4839375125)
  | 3 => (248625, 31862675, 11405725, 4839375125)
  | 4 => (248625, 31862675, 11405725, 4839375125)
  | 5 => (248625, 31862675, 11405725, 4839375125)
  | _ => (728379, 129879468, 49500198, 27263630466)
private theorem hpS : ∀ i, decide (i < 6) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_306_105_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_222_71_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_222_71_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_222_71_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_222_71_33.symm
  | 5, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_222_71_33.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 6 book 2031 2600 5573316 (323, 109, 54, 4200000) 17 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 6)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 4 1 :=
  ⟨6, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 269072⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 269084⟩
  | 4 => ⟨239, 75, 34, 3200000, 269061⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 307, 6, 2356674, 2668518, 140311928310, 138321462101, 0⟩, ⟨1, 216, 4, 2668519, 2954837, 25199288520, 24913704585, 0⟩, ⟨2, 237, 4, 2954838, 3351766, 14200812218, 13886300878, 0⟩, ⟨3, 212, 3, 3351767, 3951869, 61813873005, 61596987141, 0⟩, ⟨4, 201, 2, 3951870, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_105_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_105_53)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_105_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_105_53)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_105_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (725517, 129003696, 49300335, 26995644234)
  | 1 => (247299, 31568303, 11343318, 4774024541)
  | 2 => (247299, 31568303, 11343318, 4774024541)
  | 3 => (247299, 31568303, 11343318, 4774024541)
  | 4 => (247299, 31568303, 11343318, 4774024541)
  | _ => (725517, 129003696, 49300335, 26995644234)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_105_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_221_71_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_221_71_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_221_71_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_221_71_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 2031 2600 5573316 (323, 109, 54, 4200000) 18 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 18 4 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 269101⟩
  | 3 => ⟨239, 75, 34, 3200000, 269036⟩
  | 4 => ⟨239, 75, 34, 3200000, 269107⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 313, 6, 2487745, 2847266, 76271703961, 74287291078, 0⟩, ⟨1, 238, 4, 2847267, 3155008, 46952783229, 46622699961, 0⟩, ⟨2, 208, 3, 3155009, 3643333, 75925877415, 75708991551, 0⟩, ⟨3, 219, 3, 3643334, 4308589, 30729068595, 30514288419, 0⟩, ⟨4, 203, 2, 4308590, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_105_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_105_53)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_105_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_105_53)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_105_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (722655, 128130786, 49100472, 26729406684)
  | 1 => (245973, 31275257, 11280911, 4709261375)
  | 2 => (245973, 31275257, 11280911, 4709261375)
  | 3 => (245973, 31275257, 11280911, 4709261375)
  | 4 => (245973, 31275257, 11280911, 4709261375)
  | _ => (722655, 128130786, 49100472, 26729406684)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_304_105_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_220_71_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_220_71_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_220_71_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_220_71_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 2031 2600 5573316 (323, 109, 54, 4200000) 19 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 19 4 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 269083⟩
  | 3 => ⟨239, 75, 34, 3200000, 269118⟩
  | 4 => ⟨239, 75, 34, 3200000, 269219⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 319, 6, 2618816, 2975275, 88935371468, 86949761567, 0⟩, ⟨1, 237, 4, 2975276, 3346911, 13932012218, 13617534226, 0⟩, ⟨2, 212, 3, 3346912, 3906722, 61813873005, 61596987141, 0⟩, ⟨3, 198, 2, 3906723, 4837926, 143721253080, 143565695379, 0⟩, ⟨4, 204, 2, 4837927, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_105_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_105_53)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_105_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_105_53)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_105_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (719793, 127260738, 48900609, 26464912092)
  | 1 => (244647, 30983537, 11218504, 4645082975)
  | 2 => (244647, 30983537, 11218504, 4645082975)
  | 3 => (244647, 30983537, 11218504, 4645082975)
  | 4 => (244647, 30983537, 11218504, 4645082975)
  | _ => (719793, 127260738, 48900609, 26464912092)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_303_105_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_219_71_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_219_71_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_219_71_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_219_71_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 2031 2600 5573316 (323, 109, 54, 4200000) 20 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 4 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 269082⟩
  | 3 => ⟨239, 75, 34, 3200000, 269136⟩
  | 4 => ⟨239, 75, 34, 3200000, 269182⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 220, 4, 2749887, 3021680, 0, 0, 0⟩, ⟨1, 239, 4, 3021681, 3404063, 18383200579, 18063549677, 0⟩, ⟨2, 213, 3, 3404064, 3976360, 39119481825, 38908913025, 0⟩, ⟨3, 198, 2, 3976361, 4781311, 124348458960, 124197639057, 0⟩, ⟨4, 205, 2, 4781312, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_31)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_31)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (230256, 28116160, 10490000, 4050029200)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (230256, 28116160, 10490000, 4050029200)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_210_71_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_30)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_30)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_67_30.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (184357, 20391769, 7929180, 2650182529)
  | 1 => (243321, 30693143, 11156097, 4581486689)
  | 2 => (243321, 30693143, 11156097, 4581486689)
  | 3 => (243321, 30693143, 11156097, 4581486689)
  | 4 => (243321, 30693143, 11156097, 4581486689)
  | _ => (184357, 20391769, 7929180, 2650182529)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_189_67_30.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_218_71_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_218_71_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_218_71_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_218_71_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 2031 2600 5573316 (323, 109, 54, 4200000) 21 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 4 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 269047⟩
  | 2 => ⟨239, 75, 34, 3200000, 269105⟩
  | 3 => ⟨239, 75, 34, 3200000, 269277⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 234, 4, 2880958, 3183102, 6565629758, 6259029040, 0⟩, ⟨0, 245, 4, 3183103, 3612427, 1759188996, 1437002058, 0⟩, ⟨1, 218, 3, 3612428, 4213094, 27868273005, 27655598517, 0⟩, ⟨2, 202, 2, 4213095, 5243089, 118262053080, 118109653911, 0⟩, ⟨3, 206, 2, 5243090, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (241995, 30404075, 11093690, 4518469865)
  | 1 => (241995, 30404075, 11093690, 4518469865)
  | 2 => (241995, 30404075, 11093690, 4518469865)
  | 3 => (241995, 30404075, 11093690, 4518469865)
  | _ => (241995, 30404075, 11093690, 4518469865)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_217_71_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_217_71_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_217_71_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_217_71_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2031 2600 5573316 (323, 109, 54, 4200000) 22 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 4 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 269088⟩
  | 2 => ⟨239, 75, 34, 3200000, 269615⟩
  | 3 => ⟨239, 75, 34, 3200000, 269770⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 241, 4, 3012029, 3419698, 21922388996, 21597700561, 0⟩, ⟨1, 213, 3, 3419699, 3963216, 39119481825, 38908913025, 0⟩, ⟨2, 177, 2, 3963217, 4663413, 54594920700, 54477265383, 0⟩, ⟨3, 152, 1, 4663414, 5573316, 129260669905, 129192985772, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (240669, 30116333, 11031283, 4456029851)
  | 1 => (240669, 30116333, 11031283, 4456029851)
  | 2 => (240669, 30116333, 11031283, 4456029851)
  | 3 => (240669, 30116333, 11031283, 4456029851)
  | _ => (240669, 30116333, 11031283, 4456029851)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_216_71_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_216_71_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_216_71_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_216_71_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2031 2600 5573316 (323, 109, 54, 4200000) 23 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 4 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 119660⟩
  | 2 => ⟨239, 75, 34, 3200000, 179409⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 246, 4, 3143100, 3611083, 2824783229, 2500174591, 0⟩, ⟨1, 247, 4, 3611084, 4057732, 0, 0, 0⟩, ⟨2, 252, 4, 4057733, 4715091, 0, 0, 0⟩, ⟨0, 226, 2, 4715092, 5573316, 140233200286, 140057116097, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (239343, 29829917, 10968876, 4394163995)
  | 1 => (239343, 29829917, 10968876, 4394163995)
  | 2 => (239343, 29829917, 10968876, 4394163995)
  | _ => (239343, 29829917, 10968876, 4394163995)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_215_71_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_215_71_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_215_71_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 24 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 4 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | 1 => ⟨239, 75, 34, 3200000, 269046⟩
  | 2 => ⟨239, 75, 34, 3200000, 269132⟩
  | 3 => ⟨239, 75, 34, 3200000, 269182⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 211, 3, 3274171, 3728905, 47394726681, 47200939071, 0⟩, ⟨1, 220, 3, 3728906, 4317706, 33589864185, 33372978321, 0⟩, ⟨2, 202, 2, 4317707, 5139924, 98889258960, 98741597589, 0⟩, ⟨3, 209, 2, 5139925, 5573316, 44649261900, 44509496859, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_31)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_31)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (230256, 28116160, 10490000, 4050029200)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (230256, 28116160, 10490000, 4050029200)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_210_71_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_30)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_30)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_67_30.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (179645, 19508269, 7720488, 2484520389)
  | 1 => (238017, 29544827, 10906469, 4332869645)
  | 2 => (238017, 29544827, 10906469, 4332869645)
  | 3 => (238017, 29544827, 10906469, 4332869645)
  | _ => (179645, 19508269, 7720488, 2484520389)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_185_67_30.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_214_71_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_214_71_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_214_71_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2031 2600 5573316 (323, 109, 54, 4200000) 25 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 4 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p25

namespace p26
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 179589⟩
  | 1 => ⟨239, 75, 34, 3200000, 269020⟩
  | 2 => ⟨239, 75, 34, 3200000, 269114⟩
  | 3 => ⟨239, 75, 34, 3200000, 269272⟩
  | _ => ⟨210, 71, 31, 3200000, 179589⟩
private def bonds : List AQInterval := [⟨0, 205, 3, 3405242, 3959218, 12300361256, 12124653820, 0⟩, ⟨1, 225, 3, 3959219, 4514409, 0, 0, 0⟩, ⟨2, 205, 2, 4514410, 5492174, 89481256020, 89333594649, 0⟩, ⟨3, 209, 2, 5492175, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_31)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_31)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (230256, 28116160, 10490000, 4050029200)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (230256, 28116160, 10490000, 4050029200)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_210_71_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_30)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_30)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_67_30.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (178467, 19290339, 7668315, 2444203339)
  | 1 => (236691, 29261063, 10844062, 4272144149)
  | 2 => (236691, 29261063, 10844062, 4272144149)
  | 3 => (236691, 29261063, 10844062, 4272144149)
  | _ => (178467, 19290339, 7668315, 2444203339)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 26) (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_184_67_30.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_213_71_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_213_71_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_213_71_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2031 2600 5573316 (323, 109, 54, 4200000) 26 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 26 4 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p26

namespace p27
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 10866⟩
  | 1 => ⟨239, 75, 34, 3200000, 269027⟩
  | 2 => ⟨239, 75, 34, 3200000, 269092⟩
  | _ => ⟨323, 109, 54, 4200000, 10866⟩
private def bonds : List AQInterval := [⟨0, 291, 4, 3536313, 4157041, 277046841120, 276242978052, 0⟩, ⟨1, 228, 3, 4157042, 4609421, 0, 0, 0⟩, ⟨2, 207, 2, 4609422, 5573316, 96124450140, 95973630237, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_105_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_105_53)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_105_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_105_53)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_105_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (699759, 121250538, 47501568, 24661771956)
  | 1 => (235365, 28978625, 10781655, 4211984855)
  | 2 => (235365, 28978625, 10781655, 4211984855)
  | _ => (699759, 121250538, 47501568, 24661771956)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 27) (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_296_105_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_212_71_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_212_71_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 27 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 27 4 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p27

namespace p28
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 10793⟩
  | 1 => ⟨239, 75, 34, 3200000, 269158⟩
  | 2 => ⟨239, 75, 34, 3200000, 269135⟩
  | _ => ⟨239, 75, 34, 3200000, 10793⟩
private def bonds : List AQInterval := [⟨0, 225, 3, 3667384, 4327951, 47826642135, 47599236168, 0⟩, ⟨1, 201, 2, 4327952, 5045055, 95567661900, 95421579795, 0⟩, ⟨2, 210, 2, 5045056, 5573316, 47970858960, 47829514653, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (234039, 28697513, 10719248, 4152389111)
  | 1 => (234039, 28697513, 10719248, 4152389111)
  | 2 => (234039, 28697513, 10719248, 4152389111)
  | _ => (234039, 28697513, 10719248, 4152389111)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 28) (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_211_71_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_211_71_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_211_71_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 28 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 28 4 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p28

namespace p29
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 35689⟩
  | 1 => ⟨239, 75, 34, 3200000, 269141⟩
  | 2 => ⟨239, 75, 34, 3200000, 269192⟩
  | _ => ⟨239, 75, 34, 3200000, 35689⟩
private def bonds : List AQInterval := [⟨0, 225, 3, 3798455, 4442758, 22335455365, 22116464210, 0⟩, ⟨1, 203, 2, 4442759, 5269172, 102210856020, 102061615383, 0⟩, ⟨2, 210, 2, 5269173, 5573316, 28598064840, 28461458331, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (232713, 28417727, 10656841, 4093354265)
  | 1 => (232713, 28417727, 10656841, 4093354265)
  | 2 => (232713, 28417727, 10656841, 4093354265)
  | _ => (232713, 28417727, 10656841, 4093354265)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 29) (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_210_71_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_210_71_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_210_71_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 29 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 29 4 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p29

namespace p30
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 79912⟩
  | 1 => ⟨239, 75, 34, 3200000, 269115⟩
  | 2 => ⟨239, 75, 34, 3200000, 269226⟩
  | _ => ⟨239, 75, 34, 3200000, 79912⟩
private def bonds : List AQInterval := [⟨0, 227, 3, 3929526, 4518177, 27993046545, 27769851954, 0⟩, ⟨1, 205, 2, 4518178, 5401184, 89481256020, 89333594649, 0⟩, ⟨2, 210, 2, 5401185, 5573316, 9225270720, 9093402009, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (231387, 28139267, 10594434, 4034877665)
  | 1 => (231387, 28139267, 10594434, 4034877665)
  | 2 => (231387, 28139267, 10594434, 4034877665)
  | _ => (231387, 28139267, 10594434, 4034877665)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 30) (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_209_71_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_209_71_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_209_71_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 30 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 30 4 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p30

namespace p31
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 241, 3, 4060597, 4436823, 40604198255, 40360267957, 0⟩, ⟨0, 250, 3, 4436824, 4825634, 15445785260, 15199817161, 0⟩, ⟨0, 254, 3, 4825635, 5341001, 0, 0, 0⟩, ⟨0, 263, 3, 5341002, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (230061, 27862133, 10532027, 3976956659)
  | _ => (230061, 27862133, 10532027, 3976956659)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 31) (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_208_71_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 31 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 31 4 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 245, 3, 4191668, 4613598, 26156193911, 25912331500, 0⟩, ⟨0, 254, 3, 4613599, 4929512, 1052180955, 806289477, 0⟩, ⟨0, 256, 3, 4929513, 5505969, 0, 0, 0⟩, ⟨0, 263, 3, 5505970, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (228735, 27586325, 10469620, 3919588595)
  | _ => (228735, 27586325, 10469620, 3919588595)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 32) (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_207_71_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 32 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 32 4 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p32

namespace p33
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 249, 3, 4322739, 4764284, 11676189579, 11432403789, 0⟩, ⟨0, 256, 3, 4764285, 4956746, 0, 0, 0⟩, ⟨0, 257, 3, 4956747, 5529817, 0, 0, 0⟩, ⟨0, 263, 3, 5529818, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (227409, 27311843, 10407213, 3862770821)
  | _ => (227409, 27311843, 10407213, 3862770821)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 33) (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_206_71_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 33 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 33 4 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p33

namespace p34
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 252, 3, 4453810, 4834777, 18012176665, 17762477957, 0⟩, ⟨0, 252, 3, 4834778, 5147948, 0, 0, 0⟩, ⟨0, 261, 3, 5147949, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (226083, 27038687, 10344806, 3806500685)
  | _ => (226083, 27038687, 10344806, 3806500685)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 34) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_205_71_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 34 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 34 4 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p34

namespace p35
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 268917⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 255, 3, 4584881, 4865365, 1039376665, 791783645, 0⟩, ⟨0, 252, 3, 4865366, 5124449, 0, 0, 0⟩, ⟨1, 249, 3, 5124450, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (224757, 26766857, 10282399, 3750775535)
  | 1 => (224757, 26766857, 10282399, 3750775535)
  | _ => (224757, 26766857, 10282399, 3750775535)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 35) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_204_71_33.symm
  | 1, _ => groupStats_204_71_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 35 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 35 4 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p35

namespace p36
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 79825⟩
  | _ => ⟨239, 75, 34, 3200000, 79825⟩
private def bonds : List AQInterval := [⟨0, 253, 3, 4715952, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (223431, 26496353, 10219992, 3695592719)
  | _ => (223431, 26496353, 10219992, 3695592719)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 36) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_203_71_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 36 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 36 4 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p36

namespace p37
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1867⟩
  | _ => ⟨239, 75, 34, 3200000, 1867⟩
private def bonds : List AQInterval := [⟨0, 211, 2, 4847023, 5573316, 70665250140, 70517588769, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (222105, 26227175, 10157585, 3640949585)
  | _ => (222105, 26227175, 10157585, 3640949585)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 37) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_202_71_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 37 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 37 4 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p37

namespace p38
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 219, 2, 4978094, 5219297, 96969226620, 96808964469, 0⟩, ⟨0, 230, 2, 5219298, 5573316, 94076406106, 93908358785, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (220779, 25959323, 10095178, 3586843481)
  | _ => (220779, 25959323, 10095178, 3586843481)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 38) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_201_71_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 38 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 38 4 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p38

namespace p39
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 224, 2, 5109165, 5559077, 93798017809, 93634651118, 0⟩, ⟨0, 235, 2, 5559078, 5573316, 72025203193, 71858735138, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (219453, 25692797, 10032771, 3533271755)
  | _ => (219453, 25692797, 10032771, 3533271755)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 39) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_200_71_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 39 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 39 4 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p39

namespace p40
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 227, 2, 5240236, 5573316, 84204414877, 84041074388, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (218127, 25427597, 9970364, 3480231755)
  | _ => (218127, 25427597, 9970364, 3480231755)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 40) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_199_71_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 40 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 40 4 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p40

namespace p41
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 230, 2, 5371307, 5573316, 93065206106, 92897284237, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (216801, 25163723, 9907957, 3427720829)
  | _ => (216801, 25163723, 9907957, 3427720829)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 41) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_198_71_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 41 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 41 4 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p41

theorem choose (d : Nat) (hd : 4 - 1 ≤ d) (hdHi : d ≤ 41)
    (hLive : lamStartExact d 4 2031 2600 ≤ 5573316) (hReg : Regular d 4 1) : HasBook d 4 1 := by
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

end R4H1

end Koala7000.Anchor25QCert.RegularTail7040

end BundlePiece3
