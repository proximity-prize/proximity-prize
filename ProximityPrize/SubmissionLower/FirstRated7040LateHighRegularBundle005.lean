import ProximityPrize.SubmissionLower.FirstRated7040LateHighRegularBundle004
import ProximityPrize.SubmissionLower.FirstRated7040HighRouteCacheBundle000
import ProximityPrize.SubmissionLower.FirstRated7040LateHighRegularCacheBundle000
import ProximityPrize.SubmissionLower.FirstRated7040LateHighRegularCacheBundle010
import ProximityPrize.SubmissionLower.FirstRated7040LateHighRegularCacheBundle003
import ProximityPrize.SubmissionLower.FirstRated7040LateHighRegularCacheBundle004
import ProximityPrize.SubmissionLower.FirstRated7040LateHighRegularCacheBundle007
import ProximityPrize.SubmissionLower.FirstRated7040LateHighRegularCacheBundle008
import ProximityPrize.SubmissionLower.FirstRated7040LateHighRegularCacheBundle009
import ProximityPrize.SubmissionLower.FirstRated7040LateHighRegularCore
import ProximityPrize.SubmissionLower.FirstRated7040RegularHighCacheBundle000
import ProximityPrize.SubmissionLower.FirstRated7040RegularHighCacheBundle001
import ProximityPrize.SubmissionLower.FirstRated7040RegularHighCacheBundle004
import ProximityPrize.SubmissionLower.FirstRated7040RegularHighCacheBundle005
import ProximityPrize.SubmissionLower.FirstRated7040RegularHighCacheBundle006
import ProximityPrize.SubmissionLower.FirstRated7040RegularHighCacheBundle008
import ProximityPrize.SubmissionLower.FirstRated7040TailLowCacheBundle000
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle000
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle001
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle002
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle003
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle004
import ProximityPrize.SubmissionLower.FirstRated7040LateHighRegularCacheBundle011
import ProximityPrize.SubmissionLower.FirstRated7040LateHighRegularCacheBundle002
import ProximityPrize.SubmissionLower.FirstRated7040RegularHighCacheBundle003
import ProximityPrize.SubmissionLower.FirstRated7040RegularTailCacheBundle002
import ProximityPrize.SubmissionLower.FirstRated7040RegularTailCacheBundle003
import ProximityPrize.SubmissionLower.FirstRated7040LateHighRegularCacheBundle001
import ProximityPrize.SubmissionLower.FirstRated7040LateHighRegularCacheBundle005
import ProximityPrize.SubmissionLower.FirstRated7040RegularHighCacheBundle007
import ProximityPrize.SubmissionLower.FirstRated7040RegularTailCacheBundle001
import ProximityPrize.SubmissionLower.FirstRated7040RegularTailCacheBundle008
import ProximityPrize.SubmissionLower.FirstRated7040LateHighRegularCacheBundle006
import ProximityPrize.SubmissionLower.FirstRated7040RegularTailCacheBundle004
import ProximityPrize.SubmissionLower.FirstRated7040TailLowCacheBundle001

section BundlePiece0

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.LateHighRegular7040

namespace R14H6

namespace p8
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 208709⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 192, 2, 1011715, 1889165, 2197804650, 1961177961, 0⟩, ⟨1, 187, 2, 1889166, 4455412, 0, 0, 0⟩, ⟨2, 210, 1, 4455413, 6084920, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularHigh7040.baseRank_61_28, Koala7000.Anchor25QCert.RegularHigh7040.tailRank_61_28)
  | 1 => (Koala7000.Anchor25QCert.RegularHigh7040.baseRank_61_28, Koala7000.Anchor25QCert.RegularHigh7040.tailRank_61_28)
  | 2 => (Koala7000.Anchor25QCert.RegularHigh7040.baseRank_61_28, Koala7000.Anchor25QCert.RegularHigh7040.tailRank_61_28)
  | _ => (Koala7000.Anchor25QCert.RegularHigh7040.baseRank_61_28, Koala7000.Anchor25QCert.RegularHigh7040.tailRank_61_28)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.RegularHigh7040.rank_eq_61_28.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularHigh7040.rank_eq_61_28.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularHigh7040.rank_eq_61_28.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (198679, 25895318, 7859203, 4063829566)
  | 1 => (198679, 25895318, 7859203, 4063829566)
  | 2 => (198679, 25895318, 7859203, 4063829566)
  | _ => (198679, 25895318, 7859203, 4063829566)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 8) (b.w - 14) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_231_61_28.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_231_61_28.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_231_61_28.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 8 14 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 8 14 6 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p8

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 18601⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 194, 2, 1142786, 1766304, 0, 0, 0⟩, ⟨1, 190, 2, 1766305, 4179877, 0, 0, 0⟩, ⟨2, 182, 1, 4179878, 6084920, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularHigh7040.baseRank_61_28, Koala7000.Anchor25QCert.RegularHigh7040.tailRank_61_28)
  | 1 => (Koala7000.Anchor25QCert.RegularHigh7040.baseRank_61_28, Koala7000.Anchor25QCert.RegularHigh7040.tailRank_61_28)
  | 2 => (Koala7000.Anchor25QCert.RegularHigh7040.baseRank_61_28, Koala7000.Anchor25QCert.RegularHigh7040.tailRank_61_28)
  | _ => (Koala7000.Anchor25QCert.RegularHigh7040.baseRank_61_28, Koala7000.Anchor25QCert.RegularHigh7040.tailRank_61_28)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.RegularHigh7040.rank_eq_61_28.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularHigh7040.rank_eq_61_28.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularHigh7040.rank_eq_61_28.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (197693, 25667552, 7819386, 4011215620)
  | 1 => (197693, 25667552, 7819386, 4011215620)
  | 2 => (197693, 25667552, 7819386, 4011215620)
  | _ => (197693, 25667552, 7819386, 4011215620)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 14) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_230_61_28.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_230_61_28.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_230_61_28.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 9 14 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 9 14 6 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨284, 88, 43, 2000000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 196, 2, 1273857, 1723536, 0, 0, 0⟩, ⟨1, 231, 2, 1723537, 4058214, 73614022179, 73212109106, 0⟩, ⟨2, 181, 1, 4058215, 6084920, 97366221395, 97283235691, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_43.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_284_88_43.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularHigh7040.baseRank_61_28, Koala7000.Anchor25QCert.RegularHigh7040.tailRank_61_28)
  | 1 => (Koala7000.Anchor25QCert.TailLow7040.baseRank_74_37, Koala7000.Anchor25QCert.TailLow7040.tailRank_74_37)
  | 2 => (Koala7000.Anchor25QCert.RegularHigh7040.baseRank_61_28, Koala7000.Anchor25QCert.RegularHigh7040.tailRank_61_28)
  | _ => (Koala7000.Anchor25QCert.RegularHigh7040.baseRank_61_28, Koala7000.Anchor25QCert.RegularHigh7040.tailRank_61_28)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.RegularHigh7040.rank_eq_61_28.symm
  | 1, _ => Koala7000.Anchor25QCert.TailLow7040.rank_eq_74_37.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularHigh7040.rank_eq_61_28.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (196707, 25440772, 7779569, 3959056220)
  | 1 => (343672, 53267355, 16551432, 9919616843)
  | 2 => (196707, 25440772, 7779569, 3959056220)
  | _ => (196707, 25440772, 7779569, 3959056220)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 14) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_229_61_28.symm
  | 1, _ => groupStats_274_74_37.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_229_61_28.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 10 14 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 14 6 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨284, 88, 43, 2000000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 198, 2, 1404928, 1717525, 0, 0, 0⟩, ⟨1, 231, 2, 1717526, 4013633, 71056051871, 70654646556, 0⟩, ⟨2, 181, 1, 4013634, 6084920, 97366221395, 97283235691, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_43.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_284_88_43.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularHigh7040.baseRank_61_28, Koala7000.Anchor25QCert.RegularHigh7040.tailRank_61_28)
  | 1 => (Koala7000.Anchor25QCert.TailLow7040.baseRank_74_37, Koala7000.Anchor25QCert.TailLow7040.tailRank_74_37)
  | 2 => (Koala7000.Anchor25QCert.RegularHigh7040.baseRank_61_28, Koala7000.Anchor25QCert.RegularHigh7040.tailRank_61_28)
  | _ => (Koala7000.Anchor25QCert.RegularHigh7040.baseRank_61_28, Koala7000.Anchor25QCert.RegularHigh7040.tailRank_61_28)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.RegularHigh7040.rank_eq_61_28.symm
  | 1, _ => Koala7000.Anchor25QCert.TailLow7040.rank_eq_74_37.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularHigh7040.rank_eq_61_28.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (195721, 25214978, 7739752, 3907349394)
  | 1 => (342228, 52871699, 16480429, 9811207099)
  | 2 => (195721, 25214978, 7739752, 3907349394)
  | _ => (195721, 25214978, 7739752, 3907349394)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 14) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_228_61_28.symm
  | 1, _ => groupStats_273_74_37.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_228_61_28.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 11 14 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 14 6 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 232, 2, 1535999, 3747762, 83032132424, 82628349856, 0⟩, ⟨1, 179, 1, 3747763, 6084920, 109987021395, 109902469923, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.TailLow7040.baseRank_74_37, Koala7000.Anchor25QCert.TailLow7040.tailRank_74_37)
  | 1 => (Koala7000.Anchor25QCert.RegularHigh7040.baseRank_61_28, Koala7000.Anchor25QCert.RegularHigh7040.tailRank_61_28)
  | _ => (Koala7000.Anchor25QCert.TailLow7040.baseRank_74_37, Koala7000.Anchor25QCert.TailLow7040.tailRank_74_37)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.TailLow7040.rank_eq_74_37.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularHigh7040.rank_eq_61_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (340784, 52477487, 16409426, 9703587223)
  | 1 => (194735, 24990170, 7699935, 3856093170)
  | _ => (340784, 52477487, 16409426, 9703587223)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 14) (b.u - 6)
  | 0, _ => groupStats_272_74_37.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_227_61_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 12 14 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 14 6 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 234, 2, 1667070, 4033249, 69532918336, 69131815362, 0⟩, ⟨1, 181, 1, 4033250, 6084920, 97366221395, 97283235691, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.TailLow7040.baseRank_74_37, Koala7000.Anchor25QCert.TailLow7040.tailRank_74_37)
  | 1 => (Koala7000.Anchor25QCert.RegularHigh7040.baseRank_61_28, Koala7000.Anchor25QCert.RegularHigh7040.tailRank_61_28)
  | _ => (Koala7000.Anchor25QCert.TailLow7040.baseRank_74_37, Koala7000.Anchor25QCert.TailLow7040.tailRank_74_37)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.TailLow7040.rank_eq_74_37.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularHigh7040.rank_eq_61_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (339340, 52084719, 16338423, 9596754327)
  | 1 => (193749, 24766348, 7660118, 3805285576)
  | _ => (339340, 52084719, 16338423, 9596754327)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 14) (b.u - 6)
  | 0, _ => groupStats_271_74_37.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_226_61_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 13 14 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 14 6 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 237, 2, 1798141, 4248421, 61771121289, 61371559032, 0⟩, ⟨1, 182, 1, 4248422, 6084920, 91055821395, 90973618575, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.TailLow7040.baseRank_74_37, Koala7000.Anchor25QCert.TailLow7040.tailRank_74_37)
  | 1 => (Koala7000.Anchor25QCert.RegularHigh7040.baseRank_61_28, Koala7000.Anchor25QCert.RegularHigh7040.tailRank_61_28)
  | _ => (Koala7000.Anchor25QCert.TailLow7040.baseRank_74_37, Koala7000.Anchor25QCert.TailLow7040.tailRank_74_37)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.TailLow7040.rank_eq_74_37.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularHigh7040.rank_eq_61_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (337896, 51693395, 16267420, 9490705523)
  | 1 => (192763, 24543512, 7620301, 3754924640)
  | _ => (337896, 51693395, 16267420, 9490705523)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 14) (b.u - 6)
  | 0, _ => groupStats_270_74_37.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_225_61_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 14 14 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 14 6 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 239, 2, 1929212, 4434637, 52304358666, 51906675561, 0⟩, ⟨1, 183, 1, 4434638, 6084920, 84745421395, 84664001459, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.TailLow7040.baseRank_74_37, Koala7000.Anchor25QCert.TailLow7040.tailRank_74_37)
  | 1 => (Koala7000.Anchor25QCert.RegularHigh7040.baseRank_61_28, Koala7000.Anchor25QCert.RegularHigh7040.tailRank_61_28)
  | _ => (Koala7000.Anchor25QCert.TailLow7040.baseRank_74_37, Koala7000.Anchor25QCert.TailLow7040.tailRank_74_37)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.TailLow7040.rank_eq_74_37.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularHigh7040.rank_eq_61_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (336452, 51303515, 16196417, 9385437923)
  | 1 => (191777, 24321662, 7580484, 3705008390)
  | _ => (336452, 51303515, 16196417, 9385437923)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 14) (b.u - 6)
  | 0, _ => groupStats_269_74_37.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_224_61_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 15 14 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 14 6 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 27671⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨360, 122, 59, 4100000, 27671⟩
private def bonds : List AQInterval := [⟨0, 305, 3, 2060283, 4597954, 262134144000, 260736729408, 0⟩, ⟨1, 184, 1, 4597955, 6084920, 78435021395, 78354384343, 0⟩]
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
  | 0 => (baseRank_108_53, tailRank_108_53)
  | 1 => (Koala7000.Anchor25QCert.RegularHigh7040.baseRank_61_28, Koala7000.Anchor25QCert.RegularHigh7040.tailRank_61_28)
  | _ => (baseRank_108_53, tailRank_108_53)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 6)
  | 0, _ => rank_eq_108_53.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularHigh7040.rank_eq_61_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (879984, 174354516, 61679727, 40976434044)
  | 1 => (190791, 24100798, 7540667, 3655534854)
  | _ => (879984, 174354516, 61679727, 40976434044)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 14) (b.u - 6)
  | 0, _ => groupStats_344_108_53.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_223_61_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 16 14 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 16 14 6 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 61665⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨360, 122, 59, 4100000, 61665⟩
private def bonds : List AQInterval := [⟨0, 306, 3, 2191354, 4740926, 212540544000, 211147931520, 0⟩, ⟨1, 185, 1, 4740927, 6084920, 72124621395, 72044767227, 0⟩]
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
  | 0 => (baseRank_108_53, tailRank_108_53)
  | 1 => (Koala7000.Anchor25QCert.RegularHigh7040.baseRank_61_28, Koala7000.Anchor25QCert.RegularHigh7040.tailRank_61_28)
  | _ => (baseRank_108_53, tailRank_108_53)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 6)
  | 0, _ => rank_eq_108_53.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularHigh7040.rank_eq_61_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (876960, 173314260, 61462530, 40618585980)
  | 1 => (189805, 23880920, 7500850, 3606502060)
  | _ => (876960, 173314260, 61462530, 40618585980)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 14) (b.u - 6)
  | 0, _ => groupStats_343_108_53.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_222_61_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 17 14 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 14 6 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 61671⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨360, 122, 59, 4100000, 61671⟩
private def bonds : List AQInterval := [⟨0, 307, 3, 2322425, 4394171, 162946944000, 161559133632, 0⟩, ⟨1, 199, 1, 4394172, 6084920, 110748597969, 110654651889, 0⟩]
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
  | 0 => (baseRank_108_53, tailRank_108_53)
  | 1 => (Koala7000.Anchor25QCert.RegularHigh7040.baseRank_61_28, Koala7000.Anchor25QCert.RegularHigh7040.tailRank_61_28)
  | _ => (baseRank_108_53, tailRank_108_53)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 6)
  | 0, _ => rank_eq_108_53.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularHigh7040.rank_eq_61_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (873936, 172277028, 61245333, 40262815404)
  | 1 => (188819, 23662028, 7461033, 3557908036)
  | _ => (873936, 172277028, 61245333, 40262815404)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 14) (b.u - 6)
  | 0, _ => groupStats_342_108_53.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_221_61_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 18 14 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 18 14 6 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 5873⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 5873⟩
private def bonds : List AQInterval := [⟨0, 330, 3, 2453496, 4670030, 423936709644, 422749165926, 0⟩, ⟨1, 203, 1, 4670031, 6084920, 101519795085, 101425849005, 0⟩]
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
  | 0 => (baseRank_115_56, tailRank_115_56)
  | 1 => (Koala7000.Anchor25QCert.RegularHigh7040.baseRank_61_28, Koala7000.Anchor25QCert.RegularHigh7040.tailRank_61_28)
  | _ => (baseRank_115_56, tailRank_115_56)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 6)
  | 0, _ => rank_eq_115_56.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularHigh7040.rank_eq_61_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1055070, 221907840, 78738014, 55340612010)
  | 1 => (187833, 23444122, 7421216, 3509750810)
  | _ => (1055070, 221907840, 78738014, 55340612010)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 14) (b.u - 6)
  | 0, _ => groupStats_365_115_56.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_220_61_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 19 14 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 19 14 6 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 18617⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 18617⟩
private def bonds : List AQInterval := [⟨0, 327, 3, 2584567, 4884243, 341998983481, 340848498125, 0⟩, ⟨1, 205, 1, 4884244, 6084920, 96927793650, 96833847570, 0⟩]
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
  | 0 => (baseRank_115_56, tailRank_115_56)
  | 1 => (Koala7000.Anchor25QCert.RegularHigh7040.baseRank_61_28, Koala7000.Anchor25QCert.RegularHigh7040.tailRank_61_28)
  | _ => (baseRank_115_56, tailRank_115_56)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 6)
  | 0, _ => rank_eq_115_56.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularHigh7040.rank_eq_61_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1051650, 220659540, 78476460, 54884982510)
  | 1 => (186847, 23227202, 7381399, 3462028410)
  | _ => (1051650, 220659540, 78476460, 54884982510)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 14) (b.u - 6)
  | 0, _ => groupStats_364_115_56.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_219_61_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 20 14 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 14 6 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 41249⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 41249⟩
private def bonds : List AQInterval := [⟨0, 329, 3, 2715638, 5070587, 280473195898, 279333455744, 0⟩, ⟨1, 198, 1, 5070588, 6084920, 77231805243, 77144905119, 0⟩]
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
  | 0 => (baseRank_115_56, tailRank_115_56)
  | 1 => (Koala7000.Anchor25QCert.RegularHigh7040.baseRank_61_28, Koala7000.Anchor25QCert.RegularHigh7040.tailRank_61_28)
  | _ => (baseRank_115_56, tailRank_115_56)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 6)
  | 0, _ => rank_eq_115_56.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularHigh7040.rank_eq_61_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1048230, 219414660, 78214906, 54431846190)
  | 1 => (185861, 23011268, 7341582, 3414738864)
  | _ => (1048230, 219414660, 78214906, 54431846190)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 14) (b.u - 6)
  | 0, _ => groupStats_363_115_56.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_218_61_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 21 14 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 14 6 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 61619⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 61619⟩
private def bonds : List AQInterval := [⟨0, 331, 3, 2846709, 5236420, 252726680934, 251067522654, 0⟩, ⟨1, 199, 1, 5236421, 6084920, 70921405243, 70835288003, 0⟩]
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
  | 0 => (baseRank_115_56, tailRank_115_56)
  | 1 => (Koala7000.Anchor25QCert.RegularHigh7040.baseRank_61_28, Koala7000.Anchor25QCert.RegularHigh7040.tailRank_61_28)
  | _ => (baseRank_115_56, tailRank_115_56)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 6)
  | 0, _ => rank_eq_115_56.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularHigh7040.rank_eq_61_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1044810, 218173200, 77953352, 53981196210)
  | 1 => (184875, 22796320, 7301765, 3367880200)
  | _ => (1044810, 218173200, 77953352, 53981196210)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 14) (b.u - 6)
  | 0, _ => groupStats_362_115_56.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_217_61_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 22 14 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 14 6 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 18627⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 18627⟩
private def bonds : List AQInterval := [⟨0, 327, 3, 2977780, 5385327, 195270680934, 193616953614, 0⟩, ⟨1, 200, 1, 5385328, 6084920, 64611005243, 64525670887, 0⟩]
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
  | 0 => (baseRank_115_56, tailRank_115_56)
  | 1 => (Koala7000.Anchor25QCert.RegularHigh7040.baseRank_61_28, Koala7000.Anchor25QCert.RegularHigh7040.tailRank_61_28)
  | _ => (baseRank_115_56, tailRank_115_56)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 6)
  | 0, _ => rank_eq_115_56.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularHigh7040.rank_eq_61_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1041390, 216935160, 77691798, 53533025730)
  | 1 => (183889, 22582358, 7261948, 3321450446)
  | _ => (1041390, 216935160, 77691798, 53533025730)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 14) (b.u - 6)
  | 0, _ => groupStats_361_115_56.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_216_61_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 23 14 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 14 6 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 12590⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 12590⟩
private def bonds : List AQInterval := [⟨0, 328, 3, 3108851, 5523506, 136803883573, 135712530573, 0⟩, ⟨1, 200, 1, 5523507, 6084920, 64611005243, 64525670887, 0⟩]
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
  | 0 => (baseRank_115_56, tailRank_115_56)
  | 1 => (Koala7000.Anchor25QCert.RegularHigh7040.baseRank_61_28, Koala7000.Anchor25QCert.RegularHigh7040.tailRank_61_28)
  | _ => (baseRank_115_56, tailRank_115_56)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 6)
  | 0, _ => rank_eq_115_56.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularHigh7040.rank_eq_61_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1037970, 215700540, 77430244, 53087327910)
  | 1 => (182903, 22369382, 7222131, 3275447630)
  | _ => (1037970, 215700540, 77430244, 53087327910)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 14) (b.u - 6)
  | 0, _ => groupStats_360_115_56.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_215_61_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 24 14 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 14 6 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 18629⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 18629⟩
private def bonds : List AQInterval := [⟨0, 330, 3, 3239922, 5649055, 75450296194, 74369753107, 0⟩, ⟨1, 201, 1, 5649056, 6084920, 58300605243, 58216053771, 0⟩]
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
  | 0 => (baseRank_115_56, tailRank_115_56)
  | 1 => (Koala7000.Anchor25QCert.RegularHigh7040.baseRank_61_28, Koala7000.Anchor25QCert.RegularHigh7040.tailRank_61_28)
  | _ => (baseRank_115_56, tailRank_115_56)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 6)
  | 0, _ => rank_eq_115_56.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularHigh7040.rank_eq_61_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1034550, 214469340, 77168690, 52644095910)
  | 1 => (181917, 22157392, 7182314, 3229869780)
  | _ => (1034550, 214469340, 77168690, 52644095910)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 14) (b.u - 6)
  | 0, _ => groupStats_359_115_56.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_214_61_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 25 14 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 14 6 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p25

namespace p26
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 27688⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 27688⟩
private def bonds : List AQInterval := [⟨0, 332, 3, 3370993, 5753830, 22902680934, 21265246494, 0⟩, ⟨1, 202, 1, 5753831, 6084920, 51990205243, 51906436655, 0⟩]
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
  | 0 => (baseRank_115_56, tailRank_115_56)
  | 1 => (Koala7000.Anchor25QCert.RegularHigh7040.baseRank_61_28, Koala7000.Anchor25QCert.RegularHigh7040.tailRank_61_28)
  | _ => (baseRank_115_56, tailRank_115_56)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 6)
  | 0, _ => rank_eq_115_56.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularHigh7040.rank_eq_61_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1031130, 213241560, 76907136, 52203322890)
  | 1 => (180931, 21946388, 7142497, 3184714924)
  | _ => (1031130, 213241560, 76907136, 52203322890)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 26) (b.w - 14) (b.u - 6)
  | 0, _ => groupStats_358_115_56.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_213_61_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 26 14 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 26 14 6 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p26

namespace p27
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 8557⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 8557⟩
private def bonds : List AQInterval := [⟨0, 344, 3, 3502064, 5801223, 0, 0, 0⟩, ⟨1, 202, 1, 5801224, 6084920, 51990205243, 51906436655, 0⟩]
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
  | 0 => (baseRank_115_56, tailRank_115_56)
  | 1 => (Koala7000.Anchor25QCert.RegularHigh7040.baseRank_61_28, Koala7000.Anchor25QCert.RegularHigh7040.tailRank_61_28)
  | _ => (baseRank_115_56, tailRank_115_56)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 6)
  | 0, _ => rank_eq_115_56.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularHigh7040.rank_eq_61_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1027710, 212017200, 76645582, 51765002010)
  | 1 => (179945, 21736370, 7102680, 3139981090)
  | _ => (1027710, 212017200, 76645582, 51765002010)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 27) (b.w - 14) (b.u - 6)
  | 0, _ => groupStats_357_115_56.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_212_61_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 27 14 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 27 14 6 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p27

namespace p28
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 273, 2, 3633135, 5741311, 6387102462, 5932858108, 0⟩, ⟨1, 203, 1, 5741312, 6084920, 53625403782, 53540852310, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularHigh7040.baseRank_79_37, Koala7000.Anchor25QCert.RegularHigh7040.tailRank_79_37)
  | 1 => (Koala7000.Anchor25QCert.RegularHigh7040.baseRank_61_28, Koala7000.Anchor25QCert.RegularHigh7040.tailRank_61_28)
  | _ => (Koala7000.Anchor25QCert.RegularHigh7040.baseRank_79_37, Koala7000.Anchor25QCert.RegularHigh7040.tailRank_79_37)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.RegularHigh7040.rank_eq_79_37.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularHigh7040.rank_eq_61_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (381539, 59200637, 19547181, 10971418653)
  | 1 => (178959, 21527338, 7062863, 3095666306)
  | _ => (381539, 59200637, 19547181, 10971418653)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 28) (b.w - 14) (b.u - 6)
  | 0, _ => groupStats_272_79_37.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_211_61_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 28 14 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 28 14 6 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p28

namespace p29
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 273, 2, 3764206, 5987975, 64664816250, 64129933319, 0⟩, ⟨1, 208, 1, 5987976, 6084920, 53954997969, 53868097845, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_86_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_86_41)
  | 1 => (Koala7000.Anchor25QCert.RegularHigh7040.baseRank_61_28, Koala7000.Anchor25QCert.RegularHigh7040.tailRank_61_28)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_86_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_86_41)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_86_41.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularHigh7040.rank_eq_61_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (452088, 71795857, 25195436, 13537536397)
  | 1 => (177973, 21319292, 7023046, 3051768600)
  | _ => (452088, 71795857, 25195436, 13537536397)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 29) (b.w - 14) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_276_86_41.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_210_61_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 29 14 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 29 14 6 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p29

namespace p30
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 275, 2, 3895277, 6084920, 46228599124, 45696003436, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_86_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_86_41)
  | 1 => (Koala7000.Anchor25QCert.RegularHigh7040.baseRank_61_28, Koala7000.Anchor25QCert.RegularHigh7040.tailRank_61_28)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_86_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_86_41)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_86_41.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularHigh7040.rank_eq_61_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (450156, 71262625, 25085095, 13390364365)
  | 1 => (176987, 21112232, 6983229, 3008286000)
  | _ => (450156, 71262625, 25085095, 13390364365)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 30) (b.w - 14) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_275_86_41.symm
  | 1, _ => groupStats_209_61_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 30 14 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 30 14 6 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p30

namespace p31
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 277, 2, 4026348, 6084920, 37594544029, 37063019503, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_86_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_86_41)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_86_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_86_41)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_86_41.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (448224, 70731325, 24974754, 13244256865)
  | _ => (448224, 70731325, 24974754, 13244256865)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 31) (b.w - 14) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_274_86_41.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 3101 3349 6084920 (384, 129, 62, 4200000) 31 14 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 31 14 6 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 280, 2, 4157419, 6084920, 32793774330, 32262845400, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_86_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_86_41)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_86_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_86_41)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_86_41.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (446292, 70201957, 24864413, 13099210033)
  | _ => (446292, 70201957, 24864413, 13099210033)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 32) (b.w - 14) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_273_86_41.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 3101 3349 6084920 (384, 129, 62, 4200000) 32 14 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 32 14 6 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p32

namespace p33
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 283, 2, 4288490, 6084920, 19121872896, 18592640136, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_86_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_86_41)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_86_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_86_41)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_86_41.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (444360, 69674521, 24754072, 12955220005)
  | _ => (444360, 69674521, 24754072, 12955220005)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 33) (b.w - 14) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_272_86_41.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 3101 3349 6084920 (384, 129, 62, 4200000) 33 14 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 33 14 6 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p33

namespace p34
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 284, 2, 4419561, 6084920, 574672896, 47741148, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_86_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_86_41)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_86_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_86_41)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_86_41.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (442428, 69149017, 24643731, 12812282917)
  | _ => (442428, 69149017, 24643731, 12812282917)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 34) (b.w - 14) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_271_86_41.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 3101 3349 6084920 (384, 129, 62, 4200000) 34 14 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 34 14 6 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p34

namespace p35
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 2800⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨305, 100, 47, 3200000, 2800⟩
private def bonds : List AQInterval := [⟨0, 275, 2, 4550632, 6013889, 0, 0, 0⟩, ⟨1, 195, 1, 6013890, 6084920, 32771016985, 32694294353, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_86_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_86_41)
  | 1 => (Koala7000.Anchor25QCert.RegularHigh7040.baseRank_61_28, Koala7000.Anchor25QCert.RegularHigh7040.tailRank_61_28)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_86_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_86_41)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_86_41.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularHigh7040.rank_eq_61_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (440496, 68625445, 24533390, 12670394905)
  | 1 => (172057, 20091722, 6784144, 2797030570)
  | _ => (440496, 68625445, 24533390, 12670394905)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 35) (b.w - 14) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_270_86_41.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_204_61_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 35 14 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 35 14 6 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p35

namespace p36
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 881⟩
  | 1 => ⟨346, 104, 50, 4100000, 2050⟩
  | _ => ⟨239, 75, 34, 3200000, 881⟩
private def bonds : List AQInterval := [⟨1, 315, 2, 4681703, 5511836, 128218120194, 127737321831, 0⟩, ⟨0, 202, 1, 5511837, 6084920, 67891002324, 67804102200, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 1 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_104_50, Koala7000.Anchor25QCert.HighRoute7040.tailRank_104_50)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_104_50.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (827475, 164010220, 55881465, 38701983760)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_346_104_50.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularHigh7040.baseRank_61_28, Koala7000.Anchor25QCert.RegularHigh7040.tailRank_61_28)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_90_44, Koala7000.Anchor25QCert.UpperLow7040.tailRank_90_44)
  | _ => (Koala7000.Anchor25QCert.RegularHigh7040.baseRank_61_28, Koala7000.Anchor25QCert.RegularHigh7040.tailRank_61_28)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.RegularHigh7040.rank_eq_61_28.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_90_44.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (171071, 19890578, 6744327, 2755997194)
  | 1 => (562590, 99486780, 32909760, 21009080370)
  | _ => (171071, 19890578, 6744327, 2755997194)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 36) (b.w - 14) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_203_61_28.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_310_90_44.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 36 14 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 36 14 6 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p36

namespace p37
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | 1 => ⟨346, 104, 50, 4100000, 2050⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨1, 297, 2, 4812774, 5324559, 72831320079, 72395539134, 0⟩, ⟨0, 178, 1, 5324560, 6084920, 23382251160, 23320260801, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_31)
  | 1 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_104_50, Koala7000.Anchor25QCert.HighRoute7040.tailRank_104_50)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_31)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_31.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_104_50.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (230256, 28116160, 10490000, 4050029200)
  | 1 => (827475, 164010220, 55881465, 38701983760)
  | _ => (230256, 28116160, 10490000, 4050029200)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_210_71_31.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_346_104_50.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularHigh7040.baseRank_57_25, Koala7000.Anchor25QCert.RegularHigh7040.tailRank_57_25)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_90_44, Koala7000.Anchor25QCert.UpperLow7040.tailRank_90_44)
  | _ => (Koala7000.Anchor25QCert.RegularHigh7040.baseRank_57_25, Koala7000.Anchor25QCert.RegularHigh7040.tailRank_57_25)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.RegularHigh7040.rank_eq_57_25.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_90_44.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (124839, 12514502, 4566757, 1483885546)
  | 1 => (560475, 98831130, 32783235, 20805828870)
  | _ => (124839, 12514502, 4566757, 1483885546)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 37) (b.w - 14) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_173_57_25.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_309_90_44.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 37 14 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 37 14 6 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p37

namespace p38
private def book : Nat → BankSpec
  | 0 => ⟨217, 63, 28, 3200000, 1350⟩
  | 1 => ⟨377, 112, 54, 4100000, 802⟩
  | _ => ⟨217, 63, 28, 3200000, 1350⟩
private def bonds : List AQInterval := [⟨1, 329, 2, 4943845, 5268053, 272283682061, 271694395111, 0⟩, ⟨0, 183, 1, 5268054, 6084920, 2911872110, 2860738510, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.TailLow7040.baseRank_63_28, Koala7000.Anchor25QCert.TailLow7040.tailRank_63_28)
  | 1 => (baseRank_112_54, tailRank_112_54)
  | _ => (Koala7000.Anchor25QCert.TailLow7040.baseRank_63_28, Koala7000.Anchor25QCert.TailLow7040.tailRank_63_28)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.TailLow7040.rank_eq_63_28.symm
  | 1, _ => rank_eq_112_54.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (194706, 24099348, 7916188, 3564468474)
  | 1 => (1044890, 225339290, 76041240, 57906843280)
  | _ => (194706, 24099348, 7916188, 3564468474)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.TailLow7040.groupStats_217_63_28.symm
  | 1, _ => groupStats_377_112_54.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularHigh7040.baseRank_49_22, Koala7000.Anchor25QCert.RegularHigh7040.tailRank_49_22)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_98_48, Koala7000.Anchor25QCert.UpperLow7040.tailRank_98_48)
  | _ => (Koala7000.Anchor25QCert.RegularHigh7040.baseRank_49_22, Koala7000.Anchor25QCert.RegularHigh7040.tailRank_49_22)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.RegularHigh7040.rank_eq_49_22.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_98_48.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (100142, 10154270, 3169952, 1236867688)
  | 1 => (727209, 140557921, 46341407, 32450408809)
  | _ => (100142, 10154270, 3169952, 1236867688)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 38) (b.w - 14) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_179_49_22.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_339_98_48.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 38 14 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 38 14 6 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p38

namespace p39
private def book : Nat → BankSpec
  | 0 => ⟨377, 112, 54, 4100000, 2089⟩
  | _ => ⟨377, 112, 54, 4100000, 2089⟩
private def bonds : List AQInterval := [⟨0, 331, 2, 5074916, 5262501, 241545982061, 240959671420, 0⟩, ⟨0, 322, 2, 5262502, 6084920, 165105653325, 164555036160, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_98_48, Koala7000.Anchor25QCert.UpperLow7040.tailRank_98_48)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_98_48, Koala7000.Anchor25QCert.UpperLow7040.tailRank_98_48)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_98_48.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (724710, 139710760, 46178580, 32163221230)
  | _ => (724710, 139710760, 46178580, 32163221230)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 39) (b.w - 14) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_338_98_48.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 3101 3349 6084920 (384, 129, 62, 4200000) 39 14 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 39 14 6 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p39

namespace p40
private def book : Nat → BankSpec
  | 0 => ⟨303, 112, 54, 4100000, 5802⟩
  | 1 => ⟨239, 75, 34, 3200000, 881⟩
  | _ => ⟨303, 112, 54, 4100000, 5802⟩
private def bonds : List AQInterval := [⟨0, 291, 2, 5205987, 6084920, 9571890480, 8931984045, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_112_54, tailRank_112_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_112_54, tailRank_112_54)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_112_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (804760, 143575025, 58161730, 29956551735)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (804760, 143575025, 58161730, 29956551735)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_303_112_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_98_48, Koala7000.Anchor25QCert.UpperLow7040.tailRank_98_48)
  | 1 => (Koala7000.Anchor25QCert.RegularHigh7040.baseRank_61_28, Koala7000.Anchor25QCert.RegularHigh7040.tailRank_61_28)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_98_48, Koala7000.Anchor25QCert.UpperLow7040.tailRank_98_48)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_98_48.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularHigh7040.rank_eq_61_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (537285, 83295835, 33966555, 15094488955)
  | 1 => (167127, 19095862, 6585059, 2595856990)
  | _ => (537285, 83295835, 33966555, 15094488955)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 40) (b.w - 14) (b.u - 6)
  | 0, _ => groupStats_263_98_48.symm
  | 1, _ => groupStats_199_61_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 40 14 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 40 14 6 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p40

namespace p41
private def book : Nat → BankSpec
  | 0 => ⟨303, 112, 54, 4100000, 18611⟩
  | 1 => ⟨239, 75, 34, 3200000, 881⟩
  | _ => ⟨303, 112, 54, 4100000, 18611⟩
private def bonds : List AQInterval := [⟨0, 286, 2, 5337058, 6076213, 0, 0, 0⟩, ⟨1, 205, 1, 6076214, 6084920, 48956602324, 48872051249, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_112_54, tailRank_112_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_112_54, tailRank_112_54)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_112_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (804760, 143575025, 58161730, 29956551735)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (804760, 143575025, 58161730, 29956551735)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_303_112_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_98_48, Koala7000.Anchor25QCert.UpperLow7040.tailRank_98_48)
  | 1 => (Koala7000.Anchor25QCert.RegularHigh7040.baseRank_61_28, Koala7000.Anchor25QCert.RegularHigh7040.tailRank_61_28)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_98_48, Koala7000.Anchor25QCert.UpperLow7040.tailRank_98_48)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_98_48.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularHigh7040.rank_eq_61_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (534786, 82638598, 33803728, 14921635624)
  | 1 => (166141, 18899648, 6545242, 2556810404)
  | _ => (534786, 82638598, 33803728, 14921635624)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 41) (b.w - 14) (b.u - 6)
  | 0, _ => groupStats_262_98_48.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_198_61_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 41 14 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 41 14 6 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p41

namespace p42
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 18617⟩
  | _ => ⟨360, 122, 59, 4100000, 18617⟩
private def bonds : List AQInterval := [⟨0, 325, 2, 5468129, 6084920, 286112839424, 285465586504, 0⟩]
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
  | 0 => (baseRank_108_53, tailRank_108_53)
  | _ => (baseRank_108_53, tailRank_108_53)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 6)
  | 0, _ => rank_eq_108_53.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (801360, 148290660, 56032605, 32331843180)
  | _ => (801360, 148290660, 56032605, 32331843180)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 42) (b.w - 14) (b.u - 6)
  | 0, _ => groupStats_318_108_53.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 3101 3349 6084920 (384, 129, 62, 4200000) 42 14 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 42 14 6 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p42

namespace p43
private def book : Nat → BankSpec
  | 0 => ⟨377, 112, 54, 4100000, 2089⟩
  | _ => ⟨377, 112, 54, 4100000, 2089⟩
private def bonds : List AQInterval := [⟨0, 328, 2, 5599200, 6084920, 111887640345, 111337023180, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_98_48, Koala7000.Anchor25QCert.UpperLow7040.tailRank_98_48)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_98_48, Koala7000.Anchor25QCert.UpperLow7040.tailRank_98_48)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_98_48.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (714714, 136347106, 45527272, 31031339164)
  | _ => (714714, 136347106, 45527272, 31031339164)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 43) (b.w - 14) (b.u - 6)
  | 0, _ => groupStats_334_98_48.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 3101 3349 6084920 (384, 129, 62, 4200000) 43 14 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 43 14 6 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p43

namespace p44
private def book : Nat → BankSpec
  | 0 => ⟨217, 68, 31, 3200000, 2285⟩
  | _ => ⟨217, 68, 31, 3200000, 2285⟩
private def bonds : List AQInterval := [⟨0, 190, 1, 5730271, 6084920, 9231849270, 9170864115, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularHigh7040.baseRank_54_25, Koala7000.Anchor25QCert.RegularHigh7040.tailRank_54_25)
  | _ => (Koala7000.Anchor25QCert.RegularHigh7040.baseRank_54_25, Koala7000.Anchor25QCert.RegularHigh7040.tailRank_54_25)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 14) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.RegularHigh7040.rank_eq_54_25.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (114660, 11414845, 3996785, 1350353225)
  | _ => (114660, 11414845, 3996785, 1350353225)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 44) (b.w - 14) (b.u - 6)
  | 0, _ => groupStats_173_54_25.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 3101 3349 6084920 (384, 129, 62, 4200000) 44 14 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 44 14 6 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p44

theorem choose (d : Nat) (hd : 14 - 6 ≤ d) (hdHi : d ≤ 44)
    (hLive : lamStartExact d 14 3101 3349 ≤ 6084920) (hReg : Regular d 14 6) : HasBook d 14 6 := by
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

end R14H6

end Koala7000.Anchor25QCert.LateHighRegular7040

end BundlePiece0

section BundlePiece1

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.LateHighRegular7040

namespace R2H1

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 18647⟩
  | 1 => ⟨239, 75, 34, 3200000, 139236⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 18647⟩
private def bonds : List AQInterval := [⟨0, 379, 13, 1576199, 1801810, 279276013846, 274729311399, 0⟩, ⟨1, 247, 8, 1801811, 2281553, 0, 0, 0⟩, ⟨2, 168, 1, 2281554, 6084920, 397187025805, 397068594353, 0⟩]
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
  | 0 => (baseRank_127_61, tailRank_127_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
  | _ => (baseRank_127_61, tailRank_127_61)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_127_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1285663, 278511161, 105677853, 71040829429)
  | 1 => (266951, 35006128, 12565703, 5437681744)
  | 2 => (266951, 35006128, 12565703, 5437681744)
  | _ => (1285663, 278511161, 105677853, 71040829429)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 2) (b.u - 1)
  | 0, _ => groupStats_372_127_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_227_73_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_227_73_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 12 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 2 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 41501⟩
  | 1 => ⟨239, 75, 34, 3200000, 208973⟩
  | 2 => ⟨239, 75, 34, 3200000, 209252⟩
  | _ => ⟨210, 71, 31, 3200000, 41501⟩
private def bonds : List AQInterval := [⟨0, 217, 7, 1707270, 2038357, 482140148, 61318957, 0⟩, ⟨1, 208, 5, 2038358, 2612728, 87253565775, 86911553451, 0⟩, ⟨2, 150, 1, 2612729, 6084920, 294991855205, 294897774145, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_69_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_69_30)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_69_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_69_30)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_69_30.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (202740, 23334940, 8960240, 3158957040)
  | 1 => (265557, 34689690, 12498366, 5365850318)
  | 2 => (265557, 34689690, 12498366, 5365850318)
  | _ => (202740, 23334940, 8960240, 3158957040)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 2) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_197_69_30.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_226_73_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_226_73_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 13 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 2 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | 1 => ⟨239, 75, 34, 3200000, 208943⟩
  | 2 => ⟨239, 75, 34, 3200000, 208948⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 213, 6, 1838341, 2192718, 32059895395, 31696789667, 0⟩, ⟨1, 214, 5, 2192719, 2823629, 63733558425, 63391546101, 0⟩, ⟨2, 184, 2, 2823630, 6084920, 266985258960, 266816743179, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_69_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_69_30)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_69_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_69_30)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_69_30.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (201500, 23090660, 8903820, 3110833880)
  | 1 => (264163, 34374646, 12431029, 5294650374)
  | 2 => (264163, 34374646, 12431029, 5294650374)
  | _ => (201500, 23090660, 8903820, 3110833880)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 2) (b.u - 1)
  | 0, _ => groupStats_196_69_30.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_225_73_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_225_73_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 14 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 2 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | 1 => ⟨239, 75, 34, 3200000, 208989⟩
  | 2 => ⟨239, 75, 34, 3200000, 208997⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 220, 6, 1969412, 2408754, 29867936038, 29315760583, 0⟩, ⟨1, 204, 4, 2408755, 3158477, 115343335560, 115065243015, 0⟩, ⟨2, 185, 2, 3158478, 6084920, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_69_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_69_30)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_69_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_69_30)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_69_30.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (200260, 22847620, 8847400, 3063198040)
  | 1 => (262769, 34060996, 12363692, 5224079124)
  | 2 => (262769, 34060996, 12363692, 5224079124)
  | _ => (200260, 22847620, 8847400, 3063198040)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 2) (b.u - 1)
  | 0, _ => groupStats_195_69_30.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_224_73_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_224_73_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 15 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 2 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | 1 => ⟨239, 75, 34, 3200000, 208945⟩
  | 2 => ⟨239, 75, 34, 3200000, 209010⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 227, 6, 2100483, 2566161, 19925044068, 19374102153, 0⟩, ⟨1, 210, 4, 2566162, 3398990, 100015323800, 99734464165, 0⟩, ⟨2, 187, 2, 3398991, 6084920, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_69_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_69_30)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_69_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_69_30)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_69_30.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (199020, 22605820, 8790980, 3016047040)
  | 1 => (261375, 33748740, 12296355, 5154133780)
  | 2 => (261375, 33748740, 12296355, 5154133780)
  | _ => (199020, 22605820, 8790980, 3016047040)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 2) (b.u - 1)
  | 0, _ => groupStats_194_69_30.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_223_73_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_223_73_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 16 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 16 2 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 27770⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 27770⟩
private def bonds : List AQInterval := [⟨0, 353, 9, 2231554, 2494952, 205650394866, 202929317166, 0⟩, ⟨1, 257, 6, 2494953, 3100196, 25240374866, 24750865132, 0⟩, ⟨1, 169, 1, 3100197, 6084920, 335708631685, 335600161757, 0⟩]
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
  | 0 => (baseRank_127_61, tailRank_127_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_33)
  | _ => (baseRank_127_61, tailRank_127_61)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_127_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1264893, 270826261, 103924028, 68197374889)
  | 1 => (259981, 33437878, 12229018, 5084811554)
  | _ => (1264893, 270826261, 103924028, 68197374889)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 2) (b.u - 1)
  | 0, _ => groupStats_367_127_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_222_73_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 17 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 2 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 12506⟩
  | 1 => ⟨239, 75, 34, 3200000, 209103⟩
  | 2 => ⟨239, 75, 34, 3200000, 208682⟩
  | _ => ⟨239, 75, 34, 3200000, 12506⟩
private def bonds : List AQInterval := [⟨0, 248, 6, 2362625, 2971225, 0, 0, 0⟩, ⟨1, 177, 2, 2971226, 4212004, 217833285420, 217681372179, 0⟩, ⟨2, 238, 3, 4212005, 6084920, 0, 0, 0⟩]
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
  | 0 => (258587, 33128410, 12161681, 5016109658)
  | 1 => (258587, 33128410, 12161681, 5016109658)
  | 2 => (258587, 33128410, 12161681, 5016109658)
  | _ => (258587, 33128410, 12161681, 5016109658)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 2) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_221_73_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_221_73_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_221_73_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 18 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 18 2 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 92897⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 248, 6, 2493696, 2792529, 0, 0, 0⟩, ⟨1, 264, 6, 2792530, 3505974, 0, 0, 0⟩, ⟨0, 209, 2, 3505975, 6084920, 281100409025, 280910317882, 0⟩]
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
  | 0 => (257193, 32820336, 12094344, 4948025304)
  | 1 => (257193, 32820336, 12094344, 4948025304)
  | _ => (257193, 32820336, 12094344, 4948025304)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 2) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_220_73_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_220_73_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 19 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 19 2 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 208678⟩
  | 2 => ⟨239, 75, 34, 3200000, 208702⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 240, 5, 2624767, 3057869, 61538240864, 61149829165, 0⟩, ⟨1, 253, 5, 3057870, 3922037, 0, 0, 0⟩, ⟨2, 232, 3, 3922038, 6084920, 121196224515, 120952720992, 0⟩]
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
  | 0 => (255799, 32513656, 12027007, 4880555704)
  | 1 => (255799, 32513656, 12027007, 4880555704)
  | 2 => (255799, 32513656, 12027007, 4880555704)
  | _ => (255799, 32513656, 12027007, 4880555704)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 2) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_219_73_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_219_73_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_219_73_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 20 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 2 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 208629⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 247, 5, 2755838, 3245410, 40869426226, 40477767464, 0⟩, ⟨1, 261, 5, 3245411, 4198427, 0, 0, 0⟩, ⟨0, 251, 3, 4198428, 6084920, 0, 0, 0⟩]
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
  | 0 => (254405, 32208370, 11959670, 4813698070)
  | 1 => (254405, 32208370, 11959670, 4813698070)
  | _ => (254405, 32208370, 11959670, 4813698070)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 2) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_218_73_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_218_73_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 21 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 2 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 208619⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 250, 5, 2886909, 3368051, 8008640864, 7626870181, 0⟩, ⟨1, 265, 5, 3368052, 4349550, 0, 0, 0⟩, ⟨0, 253, 3, 4349551, 6084920, 0, 0, 0⟩]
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
  | 0 => (253011, 31904478, 11892333, 4747449614)
  | 1 => (253011, 31904478, 11892333, 4747449614)
  | _ => (253011, 31904478, 11892333, 4747449614)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 2) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_217_73_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_217_73_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 22 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 2 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 18587⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 257, 5, 3017980, 3581238, 27979789865, 27575294902, 0⟩, ⟨0, 246, 4, 3581239, 4698462, 0, 0, 0⟩, ⟨1, 284, 4, 4698463, 6084920, 0, 0, 0⟩]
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
  | 0 => (251617, 31601980, 11824996, 4681807548)
  | 1 => (251617, 31601980, 11824996, 4681807548)
  | _ => (251617, 31601980, 11824996, 4681807548)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 2) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_216_73_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_216_73_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 23 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 2 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 208578⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 257, 5, 3149051, 3770595, 0, 0, 0⟩, ⟨0, 253, 4, 3770596, 5002008, 0, 0, 0⟩, ⟨1, 285, 4, 5002009, 6084920, 0, 0, 0⟩]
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
  | 0 => (250223, 31300876, 11757659, 4616769084)
  | 1 => (250223, 31300876, 11757659, 4616769084)
  | _ => (250223, 31300876, 11757659, 4616769084)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 2) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_215_73_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_215_73_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 24 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 2 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 208656⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 263, 5, 3280122, 3936338, 0, 0, 0⟩, ⟨0, 227, 3, 3936339, 5287862, 53408132693, 53046975710, 0⟩, ⟨1, 287, 4, 5287863, 6084920, 0, 0, 0⟩]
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
  | 0 => (248829, 31001166, 11690322, 4552331434)
  | 1 => (248829, 31001166, 11690322, 4552331434)
  | _ => (248829, 31001166, 11690322, 4552331434)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 2) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_214_73_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_214_73_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 25 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 2 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p25

namespace p26
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 208694⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 241, 4, 3411193, 4057165, 26738459120, 26441012428, 0⟩, ⟨0, 229, 3, 4057166, 5426989, 31473147764, 31114712091, 0⟩, ⟨1, 288, 4, 5426990, 6084920, 0, 0, 0⟩]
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
  | 0 => (247435, 30702850, 11622985, 4488491810)
  | 1 => (247435, 30702850, 11622985, 4488491810)
  | _ => (247435, 30702850, 11622985, 4488491810)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 26) (b.w - 2) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_213_73_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_213_73_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 26 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 26 2 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p26

namespace p27
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 208871⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 247, 4, 3542264, 4282396, 46421623902, 46107753717, 0⟩, ⟨0, 236, 3, 4282397, 5873062, 10554749988, 10198909504, 0⟩, ⟨1, 288, 4, 5873063, 6084920, 0, 0, 0⟩]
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
  | 0 => (246041, 30405928, 11555648, 4425247424)
  | 1 => (246041, 30405928, 11555648, 4425247424)
  | _ => (246041, 30405928, 11555648, 4425247424)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 27) (b.w - 2) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_212_73_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_212_73_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 27 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 27 2 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p27

namespace p28
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 253, 4, 3673335, 4476469, 30428012218, 30111487691, 0⟩, ⟨0, 208, 2, 4476470, 6084920, 149058847200, 148900292943, 0⟩]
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
  | 0 => (244647, 30110400, 11488311, 4362595488)
  | _ => (244647, 30110400, 11488311, 4362595488)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 28) (b.w - 2) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_211_73_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 3101 3349 6084920 (384, 129, 62, 4200000) 28 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 28 2 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p28

namespace p29
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 259, 4, 3804406, 4661994, 14280800579, 13961658631, 0⟩, ⟨0, 206, 2, 4661995, 6084920, 119778858960, 119628605973, 0⟩]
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
  | 0 => (243253, 29816266, 11420974, 4300533214)
  | _ => (243253, 29816266, 11420974, 4300533214)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 29) (b.w - 2) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_210_73_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 3101 3349 6084920 (384, 129, 62, 4200000) 29 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 29 2 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p29

namespace p30
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 265, 4, 3935477, 4829649, 30389566041, 30054714009, 0⟩, ⟨0, 244, 3, 4829650, 6084920, 0, 0, 0⟩]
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
  | 0 => (241859, 29523526, 11353637, 4239057814)
  | _ => (241859, 29523526, 11353637, 4239057814)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 30) (b.w - 2) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_209_73_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 3101 3349 6084920 (384, 129, 62, 4200000) 30 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 30 2 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p30

namespace p31
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 269, 4, 4066548, 4953032, 8085566041, 7753481099, 0⟩, ⟨0, 244, 3, 4953033, 6084920, 0, 0, 0⟩]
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
  | 0 => (240465, 29232180, 11286300, 4178166500)
  | _ => (240465, 29232180, 11286300, 4178166500)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 31) (b.w - 2) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_208_73_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 3101 3349 6084920 (384, 129, 62, 4200000) 31 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 31 2 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 92923⟩
  | 1 => ⟨239, 75, 34, 3200000, 139348⟩
  | _ => ⟨239, 75, 34, 3200000, 92923⟩
private def bonds : List AQInterval := [⟨0, 261, 4, 4197619, 5144324, 0, 0, 0⟩, ⟨1, 272, 4, 5144325, 6084920, 0, 0, 0⟩]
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
  | 0 => (239071, 28942228, 11218963, 4117856484)
  | 1 => (239071, 28942228, 11218963, 4117856484)
  | _ => (239071, 28942228, 11218963, 4117856484)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 32) (b.w - 2) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_207_73_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_207_73_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 32 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 32 2 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p32

namespace p33
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 240, 3, 4328690, 5358178, 63077828915, 62843282506, 0⟩, ⟨0, 267, 3, 5358179, 6084920, 17788176665, 17538505747, 0⟩]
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
  | 0 => (237677, 28653670, 11151626, 4058124978)
  | _ => (237677, 28653670, 11151626, 4058124978)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 33) (b.w - 2) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_206_73_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 3101 3349 6084920 (384, 129, 62, 4200000) 33 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 33 2 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p33

namespace p34
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 246, 3, 4459761, 5569175, 82969002610, 82721545364, 0⟩, ⟨0, 273, 3, 5569176, 6084920, 0, 0, 0⟩]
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
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_205_73_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 3101 3349 6084920 (384, 129, 62, 4200000) 34 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 34 2 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p34

namespace p35
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 250, 3, 4590832, 5759403, 68341798255, 68094426761, 0⟩, ⟨0, 274, 3, 5759404, 6084920, 0, 0, 0⟩]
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
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_204_73_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 3101 3349 6084920 (384, 129, 62, 4200000) 35 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 35 2 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p35

namespace p36
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 254, 3, 4721903, 5939730, 53669793911, 53422518094, 0⟩, ⟨0, 275, 3, 5939731, 6084920, 0, 0, 0⟩]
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
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_203_73_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 3101 3349 6084920 (384, 129, 62, 4200000) 36 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 36 2 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p36

namespace p37
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 258, 3, 4852974, 6084920, 38952989579, 38705819761, 0⟩]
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
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_202_73_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 3101 3349 6084920 (384, 129, 62, 4200000) 37 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 37 2 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p37

namespace p38
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 262, 3, 4984045, 6084920, 49656972391, 49401650972, 0⟩]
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
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_201_73_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 3101 3349 6084920 (384, 129, 62, 4200000) 38 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 38 2 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p38

namespace p39
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 264, 3, 5115116, 6084920, 28981776665, 28730717041, 0⟩]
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
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_200_73_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 3101 3349 6084920 (384, 129, 62, 4200000) 39 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 39 2 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p39

namespace p40
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 269, 3, 5246187, 6084920, 16748168134, 16495239434, 0⟩]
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
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_199_73_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 3101 3349 6084920 (384, 129, 62, 4200000) 40 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 40 2 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p40

namespace p41
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 268, 3, 5377258, 6084920, 0, 0, 0⟩]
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
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_198_73_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 3101 3349 6084920 (384, 129, 62, 4200000) 41 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 41 2 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p41

namespace p42
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 269, 3, 5508329, 6084920, 0, 0, 0⟩]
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
  | 0 => (225131, 26119378, 10545593, 3546114354)
  | _ => (225131, 26119378, 10545593, 3546114354)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 42) (b.w - 2) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_197_73_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 3101 3349 6084920 (384, 129, 62, 4200000) 42 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 42 2 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p42

namespace p43
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 269, 3, 5639400, 6084920, 0, 0, 0⟩]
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
  | 0 => (223737, 25844760, 10478256, 3492014608)
  | _ => (223737, 25844760, 10478256, 3492014608)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 43) (b.w - 2) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_196_73_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 3101 3349 6084920 (384, 129, 62, 4200000) 43 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 43 2 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p43

namespace p44
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 270, 3, 5770471, 6084920, 0, 0, 0⟩]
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
  | 0 => (222343, 25571536, 10410919, 3438462704)
  | _ => (222343, 25571536, 10410919, 3438462704)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 44) (b.w - 2) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_195_73_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 3101 3349 6084920 (384, 129, 62, 4200000) 44 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 44 2 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p44

theorem choose (d : Nat) (hd : 2 - 1 ≤ d) (hdHi : d ≤ 44)
    (hLive : lamStartExact d 2 3101 3349 ≤ 6084920) (hReg : Regular d 2 1) : HasBook d 2 1 := by
  match d with
  | 0 => omega
  | 1 => exact False.elim (hReg.1 (by decide))
  | 2 => exact False.elim (hReg.1 (by decide))
  | 3 => exact False.elim (hReg.1 (by decide))
  | 4 => exact False.elim (hReg.1 (by decide))
  | 5 => exact False.elim (hReg.1 (by decide))
  | 6 => exact False.elim (hReg.1 (by decide))
  | 7 => exact False.elim (hReg.1 (by decide))
  | 8 => exact False.elim (hReg.1 (by decide))
  | 9 => exact False.elim (hReg.1 (by decide))
  | 10 => exact False.elim (hReg.1 (by decide))
  | 11 => exact False.elim (hReg.1 (by decide))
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

end R2H1

end Koala7000.Anchor25QCert.LateHighRegular7040

end BundlePiece1

section BundlePiece2

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.LateHighRegular7040

namespace R3H1

namespace p2
private def book : Nat → BankSpec
  | 0 => ⟨269, 73, 36, 3200000, 2342⟩
  | 1 => ⟨239, 75, 34, 3200000, 2342⟩
  | _ => ⟨269, 73, 36, 3200000, 2342⟩
private def bonds : List AQInterval := [⟨0, 222, 11, 262139, 894125, 39372388689, 37933813137, 0⟩, ⟨1, 184, 2, 894126, 6084920, 409386527063, 409099383523, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_36, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_36)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_36, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_36)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_36.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (328301, 49983300, 15593243, 9139861878)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (328301, 49983300, 15593243, 9139861878)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_269_73_36.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_70_35, Koala7000.Anchor25QCert.RegularTail7040.tailRank_70_35)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_70_35, Koala7000.Anchor25QCert.RegularTail7040.tailRank_70_35)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_70_35.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (301968, 45457308, 13763190, 8241625260)
  | 1 => (274720, 37343220, 12788590, 6041688140)
  | _ => (301968, 45457308, 13763190, 8241625260)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 2) (b.w - 3) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_267_70_35.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_237_72_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 2 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 2 3 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p2

namespace p3
private def book : Nat → BankSpec
  | 0 => ⟨259, 70, 34, 3200000, 2329⟩
  | 1 => ⟨239, 75, 34, 3200000, 2329⟩
  | _ => ⟨259, 70, 34, 3200000, 2329⟩
private def bonds : List AQInterval := [⟨0, 217, 10, 393210, 1026955, 28881160480, 28067887718, 0⟩, ⟨1, 178, 2, 1026956, 6084920, 321636824514, 321360567422, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.TailLow7040.baseRank_70_34, Koala7000.Anchor25QCert.TailLow7040.tailRank_70_34)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.TailLow7040.baseRank_70_34, Koala7000.Anchor25QCert.TailLow7040.tailRank_70_34)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.TailLow7040.rank_eq_70_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (291375, 42692265, 13265280, 7515886035)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (291375, 42692265, 13265280, 7515886035)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.TailLow7040.groupStats_259_70_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_33)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_33)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_67_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (265965, 38380475, 11599525, 6671970025)
  | 1 => (273360, 37020900, 12723735, 5965298300)
  | _ => (265965, 38380475, 11599525, 6671970025)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 3) (b.w - 3) (b.u - 1)
  | 0, _ => groupStats_256_67_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_236_72_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 3 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 3 3 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p3

namespace p4
private def book : Nat → BankSpec
  | 0 => ⟨289, 79, 39, 3200000, 2368⟩
  | 1 => ⟨239, 75, 34, 3200000, 2368⟩
  | _ => ⟨289, 79, 39, 3200000, 2368⟩
private def bonds : List AQInterval := [⟨0, 247, 11, 524281, 1086106, 23918680980, 22121662068, 0⟩, ⟨1, 168, 1, 1086107, 6084920, 454479816985, 454350776105, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_79_39, Koala7000.Anchor25QCert.UpperLow7040.tailRank_79_39)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_79_39, Koala7000.Anchor25QCert.UpperLow7040.tailRank_79_39)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_79_39.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (410820, 67253120, 21119920, 13213871140)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (410820, 67253120, 21119920, 13213871140)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_289_79_39.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_76_38, Koala7000.Anchor25QCert.RegularTail7040.tailRank_76_38)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_76_38, Koala7000.Anchor25QCert.RegularTail7040.tailRank_76_38)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_76_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (377208, 60726432, 18665296, 11757269160)
  | 1 => (272000, 36699940, 12658880, 5889551740)
  | _ => (377208, 60726432, 18665296, 11757269160)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 4) (b.w - 3) (b.u - 1)
  | 0, _ => groupStats_285_76_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_235_72_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 4 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 4 3 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p4

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 8543⟩
  | 1 => ⟨239, 75, 34, 3200000, 209194⟩
  | 2 => ⟨239, 75, 34, 3200000, 1987⟩
  | _ => ⟨360, 122, 59, 4100000, 8543⟩
private def bonds : List AQInterval := [⟨0, 358, 11, 1572849, 2175980, 116324796917, 112898108488, 0⟩, ⟨1, 163, 2, 2175981, 5182190, 224831703060, 224685924660, 0⟩, ⟨2, 321, 5, 5182191, 6084920, 0, 0, 0⟩]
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
  | 0 => (baseRank_119_58, tailRank_119_58)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | _ => (baseRank_119_58, tailRank_119_58)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => rank_eq_119_58.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1058991, 214653269, 81581719, 51227416641)
  | 1 => (261120, 34181220, 12140040, 5306410940)
  | 2 => (261120, 34181220, 12140040, 5306410940)
  | _ => (1058991, 214653269, 81581719, 51227416641)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 3) (b.u - 1)
  | 0, _ => groupStats_348_119_58.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_227_72_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_227_72_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 12 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 3 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 2546⟩
  | 1 => ⟨239, 75, 34, 3200000, 41626⟩
  | 2 => ⟨239, 75, 34, 3200000, 209089⟩
  | _ => ⟨360, 122, 59, 4100000, 2546⟩
private def bonds : List AQInterval := [⟨0, 350, 10, 1703920, 2189416, 142766834941, 139789381787, 0⟩, ⟨1, 148, 2, 2189417, 5123022, 170220547160, 170099051662, 0⟩, ⟨2, 259, 4, 5123023, 6084920, 0, 0, 0⟩]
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
  | 0 => (baseRank_119_58, tailRank_119_58)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | _ => (baseRank_119_58, tailRank_119_58)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => rank_eq_119_58.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1055333, 213380285, 81292206, 50784418209)
  | 1 => (259760, 33872500, 12075185, 5236331500)
  | 2 => (259760, 33872500, 12075185, 5236331500)
  | _ => (1055333, 213380285, 81292206, 50784418209)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 3) (b.u - 1)
  | 0, _ => groupStats_347_119_58.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_226_72_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_226_72_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 13 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 3 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨191, 71, 32, 3200000, 2262⟩
  | 1 => ⟨239, 75, 34, 3200000, 209504⟩
  | _ => ⟨191, 71, 32, 3200000, 2262⟩
private def bonds : List AQInterval := [⟨0, 190, 5, 1834991, 3017849, 16280925421, 16011097622, 0⟩, ⟨1, 155, 2, 3017850, 6084920, 115558150100, 115444603336, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (206580, 23247400, 9406804, 3060776620)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (206580, 23247400, 9406804, 3060776620)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.TailLow7040.groupStats_191_71_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_31)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_31)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (175104, 18348528, 7632096, 2243145168)
  | 1 => (258400, 33565140, 12010330, 5166868140)
  | _ => (175104, 18348528, 7632096, 2243145168)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 3) (b.u - 1)
  | 0, _ => groupStats_177_68_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_225_72_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 14 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 3 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 8571⟩
  | 1 => ⟨239, 75, 34, 3200000, 208730⟩
  | 2 => ⟨239, 75, 34, 3200000, 208514⟩
  | _ => ⟨384, 129, 62, 4200000, 8571⟩
private def bonds : List AQInterval := [⟨0, 375, 10, 1966062, 2425901, 172854777655, 169335966964, 0⟩, ⟨1, 246, 6, 2425902, 3232938, 0, 0, 0⟩, ⟨2, 231, 3, 3232939, 6084920, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_126_61, Koala7000.Anchor25QCert.HighRoute7040.tailRank_126_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_126_61, Koala7000.Anchor25QCert.HighRoute7040.tailRank_126_61)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_126_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1256244, 269950945, 102472019, 68303140565)
  | 1 => (257040, 33259140, 11945475, 5098018140)
  | 2 => (257040, 33259140, 11945475, 5098018140)
  | _ => (1256244, 269950945, 102472019, 68303140565)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 3) (b.u - 1)
  | 0, _ => groupStats_369_126_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_224_72_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_224_72_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 15 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 3 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 5708⟩
  | 1 => ⟨239, 75, 34, 3200000, 208941⟩
  | 2 => ⟨239, 75, 34, 3200000, 208935⟩
  | _ => ⟨210, 71, 31, 3200000, 5708⟩
private def bonds : List AQInterval := [⟨0, 207, 5, 2097133, 2510922, 21013649370, 20713042161, 0⟩, ⟨1, 209, 4, 2510923, 3291565, 52735329680, 52462670080, 0⟩, ⟨2, 190, 2, 3291566, 6084920, 201215658960, 201055302720, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_30)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_30)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_30.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (194649, 22065056, 8489381, 2941729934)
  | 1 => (255680, 32954500, 11880620, 5029778780)
  | 2 => (255680, 32954500, 11880620, 5029778780)
  | _ => (194649, 22065056, 8489381, 2941729934)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 3) (b.u - 1)
  | 0, _ => groupStats_194_68_30.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_223_72_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_223_72_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 16 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 16 3 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | 1 => ⟨239, 75, 34, 3200000, 209022⟩
  | 2 => ⟨239, 75, 34, 3200000, 208976⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 218, 5, 2228204, 2724857, 9468011155, 9153664967, 0⟩, ⟨1, 194, 3, 2724858, 3589682, 120495512695, 120287103575, 0⟩, ⟨2, 191, 2, 3589683, 6084920, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_30)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_30)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_30.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (193440, 21830510, 8435100, 2896228010)
  | 1 => (254320, 32651220, 11815765, 4962147340)
  | 2 => (254320, 32651220, 11815765, 4962147340)
  | _ => (193440, 21830510, 8435100, 2896228010)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 3) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_193_68_30.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_222_72_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_222_72_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 17 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 3 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | 1 => ⟨239, 75, 34, 3200000, 209022⟩
  | 2 => ⟨239, 75, 34, 3200000, 208950⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 222, 5, 2359275, 2786088, 0, 0, 0⟩, ⟨1, 195, 3, 2786089, 3635609, 123791508285, 123580939485, 0⟩, ⟨2, 193, 2, 3635610, 6084920, 171455661900, 171300164940, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_30)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_30)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_30.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (192231, 21597173, 8380819, 2851193969)
  | 1 => (252960, 32349300, 11750910, 4895121100)
  | 2 => (252960, 32349300, 11750910, 4895121100)
  | _ => (192231, 21597173, 8380819, 2851193969)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 3) (b.u - 1)
  | 0, _ => groupStats_192_68_30.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_221_72_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_221_72_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 18 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 18 3 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | 1 => ⟨239, 75, 34, 3200000, 208984⟩
  | 2 => ⟨239, 75, 34, 3200000, 208993⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 205, 4, 2490346, 2954837, 61791391781, 61542262768, 0⟩, ⟨1, 200, 3, 2954838, 3944547, 112975499465, 112762770985, 0⟩, ⟨2, 194, 2, 3944548, 6084920, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_30)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_30)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_30.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (191022, 21365045, 8326538, 2806625393)
  | 1 => (251600, 32048740, 11686055, 4828697340)
  | 2 => (251600, 32048740, 11686055, 4828697340)
  | _ => (191022, 21365045, 8326538, 2806625393)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 3) (b.u - 1)
  | 0, _ => groupStats_191_68_30.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_220_72_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_220_72_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 19 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 19 3 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 2721⟩
  | 1 => ⟨239, 75, 34, 3200000, 208936⟩
  | 2 => ⟨239, 75, 34, 3200000, 209084⟩
  | _ => ⟨239, 75, 34, 3200000, 2721⟩
private def bonds : List AQInterval := [⟨0, 241, 5, 2621417, 3271855, 891833540, 508038157, 0⟩, ⟨1, 208, 3, 3271856, 4489702, 84751490645, 84538762165, 0⟩, ⟨2, 195, 2, 4489703, 6084920, 0, 0, 0⟩]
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
  | 0 => (250240, 31749540, 11621200, 4762873340)
  | 1 => (250240, 31749540, 11621200, 4762873340)
  | 2 => (250240, 31749540, 11621200, 4762873340)
  | _ => (250240, 31749540, 11621200, 4762873340)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 3) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_219_72_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_219_72_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_219_72_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 20 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 3 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 61772⟩
  | 1 => ⟨239, 75, 34, 3200000, 92976⟩
  | 2 => ⟨239, 75, 34, 3200000, 208685⟩
  | _ => ⟨384, 129, 62, 4200000, 61772⟩
private def bonds : List AQInterval := [⟨0, 362, 7, 2752488, 3243113, 262166717275, 259885893916, 0⟩, ⟨1, 251, 5, 3243114, 4222892, 0, 0, 0⟩, ⟨2, 238, 3, 4222893, 6084920, 47215424515, 46981099235, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_126_61, Koala7000.Anchor25QCert.HighRoute7040.tailRank_126_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_126_61, Koala7000.Anchor25QCert.HighRoute7040.tailRank_126_61)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_126_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1231692, 260952637, 100414673, 65005189073)
  | 1 => (248880, 31451700, 11556345, 4697646380)
  | 2 => (248880, 31451700, 11556345, 4697646380)
  | _ => (1231692, 260952637, 100414673, 65005189073)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 3) (b.u - 1)
  | 0, _ => groupStats_363_126_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_218_72_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_218_72_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 21 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 3 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 138336⟩
  | 1 => ⟨239, 75, 34, 3200000, 208702⟩
  | 2 => ⟨239, 75, 34, 3200000, 208734⟩
  | _ => ⟨384, 129, 62, 4200000, 138336⟩
private def bonds : List AQInterval := [⟨0, 368, 7, 2883559, 3389739, 113175947262, 110921111920, 0⟩, ⟨1, 242, 4, 3389740, 4445805, 15656829758, 15349101163, 0⟩, ⟨2, 239, 3, 4445806, 6084920, 23164233319, 22936387079, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_126_61, Koala7000.Anchor25QCert.HighRoute7040.tailRank_126_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_126_61, Koala7000.Anchor25QCert.HighRoute7040.tailRank_126_61)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_126_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1227600, 259467241, 100071782, 64465990325)
  | 1 => (247520, 31155220, 11491490, 4633013740)
  | 2 => (247520, 31155220, 11491490, 4633013740)
  | _ => (1227600, 259467241, 100071782, 64465990325)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 3) (b.u - 1)
  | 0, _ => groupStats_362_126_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_217_72_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_217_72_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 22 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 3 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 12604⟩
  | 1 => ⟨239, 75, 34, 3200000, 208682⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 12604⟩
private def bonds : List AQInterval := [⟨0, 363, 6, 3014630, 3516739, 662040859606, 659937544078, 0⟩, ⟨1, 246, 4, 3516740, 4621353, 0, 0, 0⟩, ⟨2, 240, 3, 4621354, 6084920, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_126_61, Koala7000.Anchor25QCert.HighRoute7040.tailRank_126_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_126_61, Koala7000.Anchor25QCert.HighRoute7040.tailRank_126_61)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_126_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1223508, 257985937, 99728891, 63929758277)
  | 1 => (246160, 30860100, 11426635, 4568972700)
  | 2 => (246160, 30860100, 11426635, 4568972700)
  | _ => (1223508, 257985937, 99728891, 63929758277)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 3) (b.u - 1)
  | 0, _ => groupStats_361_126_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_216_72_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_216_72_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 23 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 3 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 208657⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 240, 4, 3145701, 3632933, 42482418055, 42166715318, 0⟩, ⟨1, 250, 4, 3632934, 4774481, 0, 0, 0⟩, ⟨0, 260, 3, 4774482, 6084920, 39480968134, 39225219146, 0⟩]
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
  | 0 => (244800, 30566340, 11361780, 4505520540)
  | 1 => (244800, 30566340, 11361780, 4505520540)
  | _ => (244800, 30566340, 11361780, 4505520540)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 3) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_215_72_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_215_72_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 24 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 3 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 208768⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 241, 4, 3276772, 3955300, 12389635621, 12084639974, 0⟩, ⟨0, 229, 3, 3955301, 5300333, 23417364241, 23059927989, 0⟩, ⟨1, 281, 4, 5300334, 6084920, 0, 0, 0⟩]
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
  | 0 => (243440, 30273940, 11296925, 4442654540)
  | 1 => (243440, 30273940, 11296925, 4442654540)
  | _ => (243440, 30273940, 11296925, 4442654540)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 3) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_214_72_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_214_72_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 25 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 3 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p25

namespace p26
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 208912⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 247, 4, 3407843, 4165284, 0, 0, 0⟩, ⟨0, 235, 3, 4165285, 5705862, 0, 0, 0⟩, ⟨1, 282, 4, 5705863, 6084920, 0, 0, 0⟩]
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
  | 0 => (242080, 29982900, 11232070, 4380371980)
  | 1 => (242080, 29982900, 11232070, 4380371980)
  | _ => (242080, 29982900, 11232070, 4380371980)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 26) (b.w - 3) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_213_72_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_213_72_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 26 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 26 3 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p26

namespace p27
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 209146⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 252, 4, 3538914, 4337063, 9051994780, 8731199327, 0⟩, ⟨0, 239, 3, 4337064, 5981110, 0, 0, 0⟩, ⟨1, 275, 4, 5981111, 6084920, 0, 0, 0⟩]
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
  | 0 => (240720, 29693220, 11167215, 4318670140)
  | 1 => (240720, 29693220, 11167215, 4318670140)
  | _ => (240720, 29693220, 11167215, 4318670140)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 27) (b.w - 3) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_212_72_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_212_72_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 27 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 27 3 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p27

namespace p28
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 208684⟩
  | 2 => ⟨239, 75, 34, 3200000, 62208⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 258, 4, 3669985, 4458804, 0, 0, 0⟩, ⟨1, 242, 3, 4458805, 6084920, 32953020120, 32718719454, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 28 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 28 3 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p28

namespace p29
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 207417⟩
  | 1 => ⟨239, 75, 34, 3200000, 208681⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 207417⟩
private def bonds : List AQInterval := [⟨0, 352, 5, 3801056, 4507332, 311997333690, 310432917078, 0⟩, ⟨1, 243, 3, 4507333, 6084920, 9004228915, 8776391012, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_126_61, Koala7000.Anchor25QCert.HighRoute7040.tailRank_126_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_72_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_72_33)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_126_61, Koala7000.Anchor25QCert.HighRoute7040.tailRank_126_61)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_126_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_72_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1198956, 249184045, 97671545, 60774208385)
  | 1 => (238000, 29117940, 11037505, 4196997740)
  | 2 => (238000, 29117940, 11037505, 4196997740)
  | _ => (1198956, 249184045, 97671545, 60774208385)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 29) (b.w - 3) (b.u - 1)
  | 0, _ => groupStats_355_126_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_210_72_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_210_72_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 29 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 29 3 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p29

namespace p30
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 234, 3, 3932127, 4768109, 87343415731, 87100624823, 0⟩, ⟨0, 248, 3, 4768110, 6084920, 0, 0, 0⟩]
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
  | 0 => (236640, 28832340, 10972650, 4137021740)
  | _ => (236640, 28832340, 10972650, 4137021740)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 30) (b.w - 3) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_209_72_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 3101 3349 6084920 (384, 129, 62, 4200000) 30 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 30 3 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p30

namespace p31
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 234, 3, 4063198, 5013028, 60681028915, 60446779859, 0⟩, ⟨0, 247, 3, 5013029, 6084920, 0, 0, 0⟩]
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
  | 0 => (235280, 28548100, 10907795, 4077615580)
  | _ => (235280, 28548100, 10907795, 4077615580)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 31) (b.w - 3) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_208_72_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 3101 3349 6084920 (384, 129, 62, 4200000) 31 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 31 3 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 239, 3, 4194269, 5231475, 49471420120, 49235070140, 0⟩, ⟨0, 265, 3, 5231476, 6084920, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 1 book 3101 3349 6084920 (384, 129, 62, 4200000) 32 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 32 3 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p32

namespace p33
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 244, 3, 4325340, 5409773, 38143411349, 37904984662, 0⟩, ⟨0, 266, 3, 5409774, 6084920, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 1 book 3101 3349 6084920 (384, 129, 62, 4200000) 33 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 33 3 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p33

namespace p34
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 249, 3, 4456411, 5591166, 51992989579, 51744201986, 0⟩, ⟨0, 266, 3, 5591167, 6084920, 0, 0, 0⟩]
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
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_205_72_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 3101 3349 6084920 (384, 129, 62, 4200000) 34 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 34 3 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p34

namespace p35
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 253, 3, 4587482, 5755440, 37317785260, 37069103666, 0⟩, ⟨0, 267, 3, 5755441, 6084920, 0, 0, 0⟩]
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
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_204_72_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 3101 3349 6084920 (384, 129, 62, 4200000) 35 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 35 3 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p35

namespace p36
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 257, 3, 4718553, 5874461, 22600980955, 22352416079, 0⟩, ⟨0, 268, 3, 5874462, 6084920, 0, 0, 0⟩]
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
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_203_72_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 3101 3349 6084920 (384, 129, 62, 4200000) 36 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 36 3 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p36

namespace p37
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1025⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1025⟩
private def bonds : List AQInterval := [⟨0, 261, 3, 4849624, 5964100, 7839376665, 7590940020, 0⟩, ⟨1, 269, 3, 5964101, 6084920, 0, 0, 0⟩]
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
  | 0 => (227120, 26871220, 10518665, 3732992940)
  | 1 => (227120, 26871220, 10518665, 3732992940)
  | _ => (227120, 26871220, 10518665, 3732992940)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 37) (b.w - 3) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_202_72_33.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_202_72_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 37 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 37 3 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p37

namespace p38
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 139248⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 139248⟩
private def bonds : List AQInterval := [⟨0, 249, 3, 4980695, 6084920, 0, 0, 0⟩]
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
  | 0 => (225760, 26596500, 10453810, 3677499500)
  | 1 => (225760, 26596500, 10453810, 3677499500)
  | _ => (225760, 26596500, 10453810, 3677499500)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 38) (b.w - 3) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_201_72_33.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_201_72_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 38 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 38 3 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p38

namespace p39
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 139226⟩
  | _ => ⟨239, 75, 34, 3200000, 139226⟩
private def bonds : List AQInterval := [⟨0, 253, 3, 5111766, 6084920, 0, 0, 0⟩]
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
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_200_72_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 3101 3349 6084920 (384, 129, 62, 4200000) 39 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 39 3 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p39

namespace p40
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 41480⟩
  | _ => ⟨239, 75, 34, 3200000, 41480⟩
private def bonds : List AQInterval := [⟨0, 253, 3, 5242837, 6084920, 0, 0, 0⟩]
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
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_199_72_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 3101 3349 6084920 (384, 129, 62, 4200000) 40 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 40 3 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p40

namespace p41
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 227, 2, 5373908, 6084920, 91276420744, 91114532084, 0⟩]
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
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_198_72_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 3101 3349 6084920 (384, 129, 62, 4200000) 41 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 41 3 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p41

namespace p42
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 227, 2, 5504979, 6084920, 91065220744, 90903358286, 0⟩]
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
  | 0 => (220320, 25511220, 10194390, 3460979340)
  | _ => (220320, 25511220, 10194390, 3460979340)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 42) (b.w - 3) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_197_72_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 3101 3349 6084920 (384, 129, 62, 4200000) 42 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 42 3 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p42

namespace p43
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 234, 2, 5636050, 6084920, 94751606106, 94583475018, 0⟩]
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
  | 0 => (218960, 25243300, 10129535, 3408199100)
  | _ => (218960, 25243300, 10129535, 3408199100)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 43) (b.w - 3) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_196_72_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 3101 3349 6084920 (384, 129, 62, 4200000) 43 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 43 3 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p43

namespace p44
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 235, 2, 5767121, 6084920, 78415609025, 78250663465, 0⟩]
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
  | 0 => (217600, 24976740, 10064680, 3355953340)
  | _ => (217600, 24976740, 10064680, 3355953340)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 44) (b.w - 3) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_195_72_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 3101 3349 6084920 (384, 129, 62, 4200000) 44 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 44 3 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p44

theorem choose (d : Nat) (hd : 3 - 1 ≤ d) (hdHi : d ≤ 44)
    (hLive : lamStartExact d 3 3101 3349 ≤ 6084920) (hReg : Regular d 3 1) : HasBook d 3 1 := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => exact p2.offer
  | 3 => exact p3.offer
  | 4 => exact p4.offer
  | 5 => exact False.elim (hReg.1 (by decide))
  | 6 => exact False.elim (hReg.1 (by decide))
  | 7 => exact False.elim (hReg.1 (by decide))
  | 8 => exact False.elim (hReg.1 (by decide))
  | 9 => exact False.elim (hReg.1 (by decide))
  | 10 => exact False.elim (hReg.1 (by decide))
  | 11 => exact False.elim (hReg.1 (by decide))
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

end R3H1

end Koala7000.Anchor25QCert.LateHighRegular7040

end BundlePiece2

section BundlePiece3

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.LateHighRegular7040

namespace R4H1

namespace p3
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨269, 73, 36, 3200000, 2342⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨1, 213, 8, 389860, 628961, 28075034064, 27370474194, 0⟩, ⟨0, 199, 8, 628962, 1023591, 18142424481, 17514692448, 0⟩, ⟨0, 176, 3, 1023592, 2197814, 291042659775, 290792082903, 0⟩, ⟨0, 258, 3, 2197815, 6084920, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_36, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_36)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_36.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (328301, 49983300, 15593243, 9139861878)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_269_73_36.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | 1 => (baseRank_69_35, tailRank_69_35)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | 1, _ => rank_eq_69_35.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (267189, 36123113, 12279423, 5817447311)
  | 1 => (292950, 43883490, 13162380, 7923995520)
  | _ => (267189, 36123113, 12279423, 5817447311)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 3) (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_236_71_33.symm
  | 1, _ => groupStats_266_69_35.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 3 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 3 4 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p3

namespace p4
private def book : Nat → BankSpec
  | 0 => ⟨191, 55, 25, 3200000, 2246⟩
  | 1 => ⟨239, 75, 34, 3200000, 209302⟩
  | _ => ⟨191, 55, 25, 3200000, 2246⟩
private def bonds : List AQInterval := [⟨0, 162, 6, 520931, 1465594, 2328804478, 2012693228, 0⟩, ⟨1, 149, 2, 1465595, 6084920, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularHigh7040.baseRank_51_24, Koala7000.Anchor25QCert.RegularHigh7040.tailRank_51_24)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | _ => (Koala7000.Anchor25QCert.RegularHigh7040.baseRank_51_24, Koala7000.Anchor25QCert.RegularHigh7040.tailRank_51_24)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularHigh7040.rank_eq_51_24.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (113750, 12044900, 3761050, 1532378750)
  | 1 => (265863, 35810177, 12217016, 5743594415)
  | _ => (113750, 12044900, 3761050, 1532378750)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 4) (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_187_51_24.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_235_71_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 4 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 4 4 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p4

namespace p5
private def book : Nat → BankSpec
  | 0 => ⟨259, 70, 34, 3200000, 2329⟩
  | 1 => ⟨239, 75, 34, 3200000, 2329⟩
  | _ => ⟨259, 70, 34, 3200000, 2329⟩
private def bonds : List AQInterval := [⟨0, 219, 7, 652002, 1538658, 42977160375, 42162097143, 0⟩, ⟨1, 184, 2, 1538659, 6084920, 300155319842, 299881727799, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.TailLow7040.baseRank_70_34, Koala7000.Anchor25QCert.TailLow7040.tailRank_70_34)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.TailLow7040.baseRank_70_34, Koala7000.Anchor25QCert.TailLow7040.tailRank_70_34)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.TailLow7040.rank_eq_70_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (291375, 42692265, 13265280, 7515886035)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (291375, 42692265, 13265280, 7515886035)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.TailLow7040.groupStats_259_70_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_66_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_66_33)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_66_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_66_33)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_66_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (256632, 36715427, 11027764, 6331364315)
  | 1 => (264537, 35498567, 12154609, 5670366065)
  | _ => (256632, 36715427, 11027764, 6331364315)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 5) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_254_66_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_234_71_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 5 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 5 4 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p5

namespace p6
private def book : Nat → BankSpec
  | 0 => ⟨259, 70, 34, 3200000, 2329⟩
  | 1 => ⟨239, 75, 34, 3200000, 2329⟩
  | _ => ⟨259, 70, 34, 3200000, 2329⟩
private def bonds : List AQInterval := [⟨0, 225, 7, 783073, 1636426, 13383560375, 12572168599, 0⟩, ⟨1, 185, 2, 1636427, 6084920, 301269750069, 300996019767, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.TailLow7040.baseRank_70_34, Koala7000.Anchor25QCert.TailLow7040.tailRank_70_34)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.TailLow7040.baseRank_70_34, Koala7000.Anchor25QCert.TailLow7040.tailRank_70_34)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.TailLow7040.rank_eq_70_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (291375, 42692265, 13265280, 7515886035)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (291375, 42692265, 13265280, 7515886035)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.TailLow7040.groupStats_259_70_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_66_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_66_33)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_66_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_66_33)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_66_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (255476, 36421803, 10977087, 6256783819)
  | 1 => (263211, 35188283, 12092202, 5597759609)
  | _ => (255476, 36421803, 10977087, 6256783819)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 6) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_253_66_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_233_71_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 6 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 6 4 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p6

namespace p7
private def book : Nat → BankSpec
  | 0 => ⟨269, 73, 36, 3200000, 2342⟩
  | 1 => ⟨239, 75, 34, 3200000, 2342⟩
  | _ => ⟨269, 73, 36, 3200000, 2342⟩
private def bonds : List AQInterval := [⟨0, 236, 7, 914144, 1738584, 10155210538, 9522934046, 0⟩, ⟨1, 157, 1, 1738585, 6084920, 354307037565, 354198594633, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_36, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_36)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_36, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_36)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_36.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (328301, 49983300, 15593243, 9139861878)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (328301, 49983300, 15593243, 9139861878)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_269_73_36.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_69_35, tailRank_69_35)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | _ => (baseRank_69_35, tailRank_69_35)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => rank_eq_69_35.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (287910, 42550410, 12931380, 7571389560)
  | 1 => (261885, 34879325, 12029795, 5525772395)
  | _ => (287910, 42550410, 12931380, 7571389560)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 7) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_262_69_35.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_232_71_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 7 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 7 4 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p7

namespace p8
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 2262⟩
  | 1 => ⟨309, 85, 41, 4200000, 2305⟩
  | _ => ⟨239, 75, 34, 3200000, 2262⟩
private def bonds : List AQInterval := [⟨1, 274, 8, 1045215, 1721491, 34129355400, 32520422781, 0⟩, ⟨0, 153, 1, 1721492, 6084920, 339177443445, 339073211889, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_85_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_85_41)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_85_41.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (505575, 88556580, 27953555, 18605893320)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 1, _ => groupStats_309_85_41.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_81_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_81_40)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_81_40.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (260559, 34571693, 11967388, 5454401771)
  | 1 => (450303, 76642202, 23747241, 15675097942)
  | _ => (260559, 34571693, 11967388, 5454401771)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 8) (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_231_71_33.symm
  | 1, _ => groupStats_301_81_40.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 8 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 8 4 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p8

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨377, 112, 54, 4100000, 2089⟩
  | 1 => ⟨239, 75, 34, 3200000, 209048⟩
  | 2 => ⟨239, 75, 34, 3200000, 209065⟩
  | _ => ⟨377, 112, 54, 4100000, 2089⟩
private def bonds : List AQInterval := [⟨0, 347, 10, 1176286, 1706112, 119955551100, 115795721580, 0⟩, ⟨1, 185, 4, 1706113, 3585889, 104879353200, 104609561925, 0⟩, ⟨2, 206, 3, 3585890, 6084920, 0, 0, 0⟩]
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
  | 0 => (baseRank_108_53, tailRank_108_53)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | _ => (baseRank_108_53, tailRank_108_53)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => rank_eq_108_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (952560, 200227860, 66892455, 50203758780)
  | 1 => (259233, 34265387, 11904981, 5383645085)
  | 2 => (259233, 34265387, 11904981, 5383645085)
  | _ => (952560, 200227860, 66892455, 50203758780)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_368_108_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_230_71_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_230_71_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 9 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 9 4 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 93146⟩
  | 1 => ⟨239, 75, 34, 3200000, 209164⟩
  | 2 => ⟨346, 103, 50, 4100000, 2050⟩
  | _ => ⟨239, 75, 34, 3200000, 93146⟩
private def bonds : List AQInterval := [⟨2, 322, 9, 1307357, 1849458, 21618357258, 19614294906, 0⟩, ⟨0, 170, 3, 1849459, 3857644, 146101952385, 145906123401, 0⟩, ⟨1, 205, 3, 3857645, 6084920, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.RegularHigh7040.baseRank_103_50, Koala7000.Anchor25QCert.RegularHigh7040.tailRank_103_50)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularHigh7040.rank_eq_103_50.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (813807, 161111295, 54459993, 38003849163)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => groupStats_346_103_50.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | 2 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_99_49, Koala7000.Anchor25QCert.RegularTail7040.tailRank_99_49)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_99_49.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (257907, 33960407, 11842574, 5313499685)
  | 1 => (257907, 33960407, 11842574, 5313499685)
  | 2 => (733125, 140768075, 47180525, 32234098225)
  | _ => (257907, 33960407, 11842574, 5313499685)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_229_71_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_229_71_33.symm
  | 2, _ => groupStats_336_99_49.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 10 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 4 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p10

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 209050⟩
  | 1 => ⟨239, 75, 34, 3200000, 209172⟩
  | 2 => ⟨384, 127, 62, 4200000, 1569⟩
  | 3 => ⟨384, 129, 62, 4200000, 1869⟩
  | _ => ⟨239, 75, 34, 3200000, 209050⟩
private def bonds : List AQInterval := [⟨2, 371, 10, 1569499, 1796613, 66930432030, 61617020157, 0⟩, ⟨3, 371, 10, 1796614, 2023727, 0, 0, 0⟩, ⟨0, 192, 4, 2023728, 4004553, 60047359080, 59785464135, 0⟩, ⟨1, 207, 3, 4004554, 6084920, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (baseRank_127_62, tailRank_127_62)
  | 3 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => rank_eq_127_62.symm
  | 3, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (1336797, 297666369, 110048421, 78258219039)
  | 3 => (1373022, 306366690, 114703302, 80603311488)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => groupStats_384_127_62.symm
  | 3, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | 2 => (baseRank_123_61, tailRank_123_61)
  | 3 => (baseRank_125_61, tailRank_125_61)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | 2, _ => rank_eq_123_61.symm
  | 3, _ => rank_eq_125_61.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (255255, 33354425, 11717760, 5175032135)
  | 1 => (255255, 33354425, 11717760, 5175032135)
  | 2 => (1216719, 262452603, 97025691, 66845365503)
  | 3 => (1251315, 270493600, 101332862, 68944244590)
  | _ => (255255, 33354425, 11717760, 5175032135)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_227_71_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_227_71_33.symm
  | 2, _ => groupStats_372_123_61.symm
  | 3, _ => groupStats_372_125_61.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 3101 3349 6084920 (384, 129, 62, 4200000) 12 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 4 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 2082⟩
  | 1 => ⟨239, 75, 34, 3200000, 62269⟩
  | 2 => ⟨239, 75, 34, 3200000, 209538⟩
  | _ => ⟨360, 122, 59, 4100000, 2082⟩
private def bonds : List AQInterval := [⟨0, 350, 9, 1700570, 2314735, 86597260974, 83794381821, 0⟩, ⟨1, 152, 2, 2314736, 5350246, 165282935400, 165157383753, 0⟩, ⟨2, 209, 3, 5350247, 6084920, 0, 0, 0⟩]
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
  | 0 => (baseRank_118_58, tailRank_118_58)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | _ => (baseRank_118_58, tailRank_118_58)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => rank_eq_118_58.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1040111, 210062833, 79480788, 49974781859)
  | 1 => (253929, 33053423, 11655353, 5106704681)
  | 2 => (253929, 33053423, 11655353, 5106704681)
  | _ => (1040111, 210062833, 79480788, 49974781859)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_347_118_58.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_226_71_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_226_71_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 13 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 4 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨289, 100, 48, 3200000, 2389⟩
  | 1 => ⟨239, 75, 34, 3200000, 2389⟩
  | _ => ⟨289, 100, 48, 3200000, 2389⟩
private def bonds : List AQInterval := [⟨0, 283, 7, 1831641, 2722383, 0, 0, 0⟩, ⟨1, 193, 2, 2722384, 6084920, 243350032500, 243173944341, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularHigh7040.baseRank_100_48, Koala7000.Anchor25QCert.RegularHigh7040.tailRank_100_48)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.RegularHigh7040.baseRank_100_48, Koala7000.Anchor25QCert.RegularHigh7040.tailRank_100_48)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularHigh7040.rank_eq_100_48.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (623280, 105082411, 40291622, 20842890929)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (623280, 105082411, 40291622, 20842890929)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_289_100_48.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_96_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_96_47)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_96_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_96_47)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_96_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (547200, 87892600, 33963728, 16597013000)
  | 1 => (252603, 32753747, 11592946, 5038977905)
  | _ => (547200, 87892600, 33963728, 16597013000)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_275_96_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_225_71_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 14 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 4 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 18631⟩
  | 1 => ⟨239, 75, 34, 3200000, 92880⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 18631⟩
private def bonds : List AQInterval := [⟨0, 373, 9, 1962712, 2413099, 126172337763, 122880302603, 0⟩, ⟨1, 240, 5, 2413100, 3237055, 0, 0, 0⟩, ⟨2, 210, 2, 3237056, 6084920, 242089200286, 241900479587, 0⟩]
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
  | 0 => (baseRank_125_61, tailRank_125_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | _ => (baseRank_125_61, tailRank_125_61)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => rank_eq_125_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1239225, 266008210, 100327625, 67280156840)
  | 1 => (251277, 32455397, 11530539, 4971849155)
  | 2 => (251277, 32455397, 11530539, 4971849155)
  | _ => (1239225, 266008210, 100327625, 67280156840)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_369_125_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_224_71_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_224_71_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 15 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 4 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 18603⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 208596⟩
  | _ => ⟨384, 129, 62, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 372, 8, 2093783, 2254374, 358475205669, 355505771121, 0⟩, ⟨1, 232, 5, 2254375, 2912932, 0, 0, 0⟩, ⟨2, 215, 3, 2912933, 4287269, 121519433319, 121279384887, 0⟩, ⟨3, 268, 4, 4287270, 6084920, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1373022, 306366690, 114703302, 80603311488)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1373022, 306366690, 114703302, 80603311488)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_125_61, tailRank_125_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | _ => (baseRank_125_61, tailRank_125_61)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => rank_eq_125_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1235195, 264521140, 99992546, 66731428010)
  | 1 => (249951, 32158373, 11468132, 4905315779)
  | 2 => (249951, 32158373, 11468132, 4905315779)
  | 3 => (249951, 32158373, 11468132, 4905315779)
  | _ => (1235195, 264521140, 99992546, 66731428010)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_368_125_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_223_71_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_223_71_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_223_71_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 3101 3349 6084920 (384, 129, 62, 4200000) 16 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 16 4 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨191, 71, 32, 3200000, 2262⟩
  | 1 => ⟨239, 75, 34, 3200000, 209524⟩
  | _ => ⟨191, 71, 32, 3200000, 2262⟩
private def bonds : List AQInterval := [⟨0, 187, 4, 2224854, 3658181, 8348262850, 8133978527, 0⟩, ⟨1, 161, 2, 3658182, 6084920, 43513355980, 43411081634, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (206580, 23247400, 9406804, 3060776620)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (206580, 23247400, 9406804, 3060776620)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.TailLow7040.groupStats_191_71_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_31)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_31)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_67_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (167536, 17263904, 7201328, 2075106224)
  | 1 => (248625, 31862675, 11405725, 4839375125)
  | _ => (167536, 17263904, 7201328, 2075106224)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_174_67_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_222_71_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 17 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 4 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 41301⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 208645⟩
  | _ => ⟨384, 129, 62, 4200000, 41301⟩
private def bonds : List AQInterval := [⟨0, 374, 8, 2355925, 3039490, 0, 0, 0⟩, ⟨1, 240, 4, 3039491, 4208699, 7423909466, 6950280389, 0⟩, ⟨2, 240, 3, 4208700, 6084920, 0, 0, 0⟩]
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
  | 0 => (baseRank_125_61, tailRank_125_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | _ => (baseRank_125_61, tailRank_125_61)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => rank_eq_125_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1227135, 261559090, 99322388, 65642872620)
  | 1 => (247299, 31568303, 11343318, 4774024541)
  | 2 => (247299, 31568303, 11343318, 4774024541)
  | _ => (1227135, 261559090, 99322388, 65642872620)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_366_125_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_221_71_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_221_71_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 18 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 18 4 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | 1 => ⟨239, 75, 34, 3200000, 208952⟩
  | 2 => ⟨239, 75, 34, 3200000, 208970⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 209, 4, 2486996, 3029080, 25330396731, 24961607537, 0⟩, ⟨1, 203, 3, 3029081, 4094677, 87177086235, 86962306059, 0⟩, ⟨2, 197, 2, 4094678, 6084920, 121026861900, 120877621263, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_30)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_30)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_67_30.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (186713, 20840587, 8033526, 2735682947)
  | 1 => (245973, 31275257, 11280911, 4709261375)
  | 2 => (245973, 31275257, 11280911, 4709261375)
  | _ => (186713, 20840587, 8033526, 2735682947)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_191_67_30.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_220_71_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_220_71_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 19 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 19 4 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | 1 => ⟨239, 75, 34, 3200000, 208918⟩
  | 2 => ⟨239, 75, 34, 3200000, 209006⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 215, 4, 2618067, 3214018, 12031361395, 11776342490, 0⟩, ⟨1, 208, 3, 3214019, 4363648, 75925877415, 75708991551, 0⟩, ⟨2, 198, 2, 4363649, 6084920, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_30)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_30)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_67_30.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (185535, 20615589, 7981353, 2692708329)
  | 1 => (244647, 30983537, 11218504, 4645082975)
  | 2 => (244647, 30983537, 11218504, 4645082975)
  | _ => (185535, 20615589, 7981353, 2692708329)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_190_67_30.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_219_71_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_219_71_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 20 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 4 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 27755⟩
  | 1 => ⟨239, 75, 34, 3200000, 208920⟩
  | 2 => ⟨239, 75, 34, 3200000, 208997⟩
  | _ => ⟨210, 71, 31, 3200000, 27755⟩
private def bonds : List AQInterval := [⟨0, 214, 4, 2749138, 3277873, 0, 0, 0⟩, ⟨1, 209, 3, 3277874, 4411226, 53231486235, 53020917435, 0⟩, ⟨2, 199, 2, 4411227, 6084920, 88924467780, 88781544207, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_30)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_30)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_67_30.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (184357, 20391769, 7929180, 2650182529)
  | 1 => (243321, 30693143, 11156097, 4581486689)
  | 2 => (243321, 30693143, 11156097, 4581486689)
  | _ => (184357, 20391769, 7929180, 2650182529)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_189_67_30.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_218_71_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_218_71_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 21 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 4 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 41334⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 139356⟩
  | _ => ⟨384, 129, 62, 4200000, 41334⟩
private def bonds : List AQInterval := [⟨0, 372, 7, 2880209, 3671852, 0, 0, 0⟩, ⟨1, 230, 3, 3671853, 5175170, 60389647487, 60027624361, 0⟩, ⟨2, 272, 4, 5175171, 6084920, 0, 0, 0⟩]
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
  | 0 => (baseRank_125_61, tailRank_125_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | _ => (baseRank_125_61, tailRank_125_61)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => rank_eq_125_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1211015, 255683350, 97982072, 63501145240)
  | 1 => (241995, 30404075, 11093690, 4518469865)
  | 2 => (241995, 30404075, 11093690, 4518469865)
  | _ => (1211015, 255683350, 97982072, 63501145240)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_362_125_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_217_71_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_217_71_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 22 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 4 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 41324⟩
  | 1 => ⟨239, 75, 34, 3200000, 27740⟩
  | 2 => ⟨239, 75, 34, 3200000, 208764⟩
  | _ => ⟨384, 129, 62, 4200000, 41324⟩
private def bonds : List AQInterval := [⟨0, 363, 6, 3011280, 3606637, 384971059606, 382893933771, 0⟩, ⟨1, 253, 4, 3606638, 4846853, 0, 0, 0⟩, ⟨2, 244, 3, 4846854, 6084920, 0, 0, 0⟩]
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
  | 0 => (baseRank_125_61, tailRank_125_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | _ => (baseRank_125_61, tailRank_125_61)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => rank_eq_125_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1206985, 254224490, 97646993, 62973037920)
  | 1 => (240669, 30116333, 11031283, 4456029851)
  | 2 => (240669, 30116333, 11031283, 4456029851)
  | _ => (1206985, 254224490, 97646993, 62973037920)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_361_125_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_216_71_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_216_71_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 23 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 4 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 242, 4, 3142351, 3826028, 0, 0, 0⟩, ⟨0, 227, 3, 3826029, 5146272, 0, 0, 0⟩, ⟨0, 263, 3, 5146273, 6084920, 0, 0, 0⟩]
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
  | 0 => (239343, 29829917, 10968876, 4394163995)
  | _ => (239343, 29829917, 10968876, 4394163995)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_215_71_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 3101 3349 6084920 (384, 129, 62, 4200000) 24 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 4 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 92386⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 92386⟩
private def bonds : List AQInterval := [⟨0, 366, 6, 3273422, 3913200, 55208290540, 53254015958, 0⟩, ⟨1, 229, 3, 3913201, 5239353, 0, 0, 0⟩, ⟨1, 264, 3, 5239354, 6084920, 0, 0, 0⟩]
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
  | 0 => (baseRank_125_61, tailRank_125_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | _ => (baseRank_125_61, tailRank_125_61)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => rank_eq_125_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1198925, 251318860, 96976835, 61925556290)
  | 1 => (238017, 29544827, 10906469, 4332869645)
  | _ => (1198925, 251318860, 96976835, 61925556290)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_359_125_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_214_71_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 25 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 4 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p25

namespace p26
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | 1 => ⟨239, 75, 34, 3200000, 208944⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 213, 3, 3404493, 4411735, 30197930464, 30007778183, 0⟩, ⟨1, 202, 2, 4411736, 6084920, 98889258960, 98741597589, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_30)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_30)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_67_30.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (178467, 19290339, 7668315, 2444203339)
  | 1 => (236691, 29261063, 10844062, 4272144149)
  | _ => (178467, 19290339, 7668315, 2444203339)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 26) (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_184_67_30.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_213_71_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 26 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 26 4 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p26

namespace p27
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | 1 => ⟨239, 75, 34, 3200000, 208965⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 217, 3, 3535564, 4606760, 27048198071, 26770607423, 0⟩, ⟨1, 203, 2, 4606761, 6084920, 82838061900, 82693559061, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_30)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_30)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_67_30.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (177289, 19073587, 7616142, 2404320971)
  | 1 => (235365, 28978625, 10781655, 4211984855)
  | _ => (177289, 19073587, 7616142, 2404320971)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 27) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_183_67_30.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_212_71_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 27 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 27 4 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p27

namespace p28
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 18675⟩
  | 1 => ⟨239, 75, 34, 3200000, 208659⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 18675⟩
private def bonds : List AQInterval := [⟨0, 349, 5, 3666635, 4373747, 236750090850, 235175779410, 0⟩, ⟨1, 242, 3, 4373748, 6004938, 0, 0, 0⟩, ⟨2, 270, 3, 6004939, 6084920, 0, 0, 0⟩]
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
  | 0 => (baseRank_125_61, tailRank_125_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | _ => (baseRank_125_61, tailRank_125_61)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => rank_eq_125_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1186835, 246990640, 95971598, 60376045470)
  | 1 => (234039, 28697513, 10719248, 4152389111)
  | 2 => (234039, 28697513, 10719248, 4152389111)
  | _ => (1186835, 246990640, 95971598, 60376045470)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 28) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_356_125_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_211_71_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_211_71_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 28 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 28 4 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p28

namespace p29
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 229, 3, 3797706, 4681078, 33663437726, 33436038508, 0⟩, ⟨0, 250, 3, 4681079, 6084920, 0, 0, 0⟩]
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
  | 0 => (232713, 28417727, 10656841, 4093354265)
  | _ => (232713, 28417727, 10656841, 4093354265)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 29) (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_210_71_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 3101 3349 6084920 (384, 129, 62, 4200000) 29 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 29 4 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p29

namespace p30
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 208695⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 235, 3, 3928777, 4913177, 49820211349, 49580336009, 0⟩, ⟨1, 249, 3, 4913178, 6084920, 0, 0, 0⟩]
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
  | 0 => (231387, 28139267, 10594434, 4034877665)
  | 1 => (231387, 28139267, 10594434, 4034877665)
  | _ => (231387, 28139267, 10594434, 4034877665)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 30) (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_209_71_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_209_71_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 30 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 30 4 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p30

namespace p31
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 208733⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 239, 3, 4059848, 5098517, 35461806975, 35221976496, 0⟩, ⟨1, 250, 3, 5098518, 6084920, 0, 0, 0⟩]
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
  | 0 => (230061, 27862133, 10532027, 3976956659)
  | 1 => (230061, 27862133, 10532027, 3976956659)
  | _ => (230061, 27862133, 10532027, 3976956659)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 31) (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_208_71_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_208_71_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 31 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 31 4 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 208777⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 243, 3, 4190919, 5248450, 21074602610, 20834824138, 0⟩, ⟨1, 250, 3, 5248451, 6084920, 0, 0, 0⟩]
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
  | 0 => (228735, 27586325, 10469620, 3919588595)
  | 1 => (228735, 27586325, 10469620, 3919588595)
  | _ => (228735, 27586325, 10469620, 3919588595)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 32) (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_207_71_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_207_71_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 32 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 32 4 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p32

namespace p33
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 208799⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 248, 3, 4321990, 5380064, 9183393911, 8941637188, 0⟩, ⟨1, 251, 3, 5380065, 6084920, 0, 0, 0⟩]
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
  | 0 => (227409, 27311843, 10407213, 3862770821)
  | 1 => (227409, 27311843, 10407213, 3862770821)
  | _ => (227409, 27311843, 10407213, 3862770821)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 33) (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_206_71_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_206_71_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 33 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 33 4 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p33

namespace p34
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 208808⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 251, 3, 4453061, 5410826, 15708180955, 15460471217, 0⟩, ⟨1, 251, 3, 5410827, 6084920, 0, 0, 0⟩]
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
  | 0 => (226083, 27038687, 10344806, 3806500685)
  | 1 => (226083, 27038687, 10344806, 3806500685)
  | _ => (226083, 27038687, 10344806, 3806500685)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 34) (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_205_71_33.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_205_71_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 34 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 34 4 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p34

namespace p35
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 208772⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 253, 3, 4584132, 5351318, 0, 0, 0⟩, ⟨1, 252, 3, 5351319, 6084920, 0, 0, 0⟩]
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
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_204_71_33.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_204_71_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 35 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 35 4 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p35

namespace p36
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 5734⟩
  | 1 => ⟨239, 75, 34, 3200000, 62105⟩
  | _ => ⟨239, 75, 34, 3200000, 5734⟩
private def bonds : List AQInterval := [⟨0, 243, 3, 4715203, 5708524, 0, 0, 0⟩, ⟨1, 253, 3, 5708525, 6084920, 0, 0, 0⟩]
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
  | 0 => (223431, 26496353, 10219992, 3695592719)
  | 1 => (223431, 26496353, 10219992, 3695592719)
  | _ => (223431, 26496353, 10219992, 3695592719)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 36) (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_203_71_33.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_203_71_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 36 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 36 4 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p36

namespace p37
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 41442⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 41442⟩
private def bonds : List AQInterval := [⟨0, 337, 4, 4846274, 6035320, 0, 0, 0⟩, ⟨1, 241, 2, 6035321, 6084920, 53903597386, 53737072163, 0⟩]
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
  | 0 => (baseRank_125_61, tailRank_125_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | _ => (baseRank_125_61, tailRank_125_61)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => rank_eq_125_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1150565, 234223600, 92955887, 55881805590)
  | 1 => (222105, 26227175, 10157585, 3640949585)
  | _ => (1150565, 234223600, 92955887, 55881805590)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 37) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_347_125_61.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_202_71_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 37 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 37 4 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p37

namespace p38
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 218, 2, 4977345, 6084920, 93737229560, 93578535559, 0⟩]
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
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_201_71_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 3101 3349 6084920 (384, 129, 62, 4200000) 38 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 38 4 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p38

namespace p39
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 222, 2, 5108416, 6084920, 87449223681, 87288975822, 0⟩]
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
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_200_71_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 3101 3349 6084920 (384, 129, 62, 4200000) 39 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 39 4 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p39

namespace p40
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 226, 2, 5239487, 6084920, 81068417809, 80906630384, 0⟩]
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
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_199_71_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 3101 3349 6084920 (384, 129, 62, 4200000) 40 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 40 4 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p40

namespace p41
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 230, 2, 5370558, 6084920, 93065206106, 92897284237, 0⟩]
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
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_198_71_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 3101 3349 6084920 (384, 129, 62, 4200000) 41 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 41 4 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p41

namespace p42
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 231, 2, 5501629, 6084920, 77330809025, 77165998048, 0⟩]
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
  | 0 => (215475, 24901175, 9845550, 3375736325)
  | _ => (215475, 24901175, 9845550, 3375736325)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 42) (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_197_71_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 3101 3349 6084920 (384, 129, 62, 4200000) 42 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 42 4 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p42

namespace p43
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 232, 2, 5632700, 6084920, 61564411949, 61402717819, 0⟩]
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
  | 0 => (214149, 24639953, 9783143, 3324275591)
  | _ => (214149, 24639953, 9783143, 3324275591)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 43) (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_196_71_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 3101 3349 6084920 (384, 129, 62, 4200000) 43 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 43 4 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p43

namespace p44
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 239, 2, 5763771, 6084920, 63689197386, 63521458137, 0⟩]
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
  | 0 => (212823, 24380057, 9720736, 3273335975)
  | _ => (212823, 24380057, 9720736, 3273335975)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 44) (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_195_71_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 3101 3349 6084920 (384, 129, 62, 4200000) 44 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 44 4 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p44

theorem choose (d : Nat) (hd : 4 - 1 ≤ d) (hdHi : d ≤ 44)
    (hLive : lamStartExact d 4 3101 3349 ≤ 6084920) (hReg : Regular d 4 1) : HasBook d 4 1 := by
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
  | 11 => exact False.elim (hReg.2 (by decide))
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

end R4H1

end Koala7000.Anchor25QCert.LateHighRegular7040

end BundlePiece3

section BundlePiece4

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.LateHighRegular7040

namespace R4H2

namespace p2
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 208709⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 246, 11, 258789, 695711, 9766517922, 7271320518, 0⟩, ⟨1, 197, 8, 695712, 1181438, 0, 0, 0⟩, ⟨2, 186, 2, 1181439, 6084920, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_89_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_89_41)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_89_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_89_41)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_89_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (523761, 89337094, 30189726, 18155662966)
  | 1 => (267300, 36271840, 12258620, 5865220900)
  | 2 => (267300, 36271840, 12258620, 5865220900)
  | _ => (523761, 89337094, 30189726, 18155662966)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 2) (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_298_89_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_237_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_237_71_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 2 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 2 4 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p2

namespace p3
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 139217⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨269, 73, 36, 3200000, 2342⟩
  | _ => ⟨239, 75, 34, 3200000, 139217⟩
private def bonds : List AQInterval := [⟨2, 212, 8, 389860, 824785, 27780645312, 27080587422, 0⟩, ⟨0, 205, 8, 824786, 1314821, 0, 0, 0⟩, ⟨1, 188, 2, 1314822, 6084920, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_36, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_36)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_36.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (328301, 49983300, 15593243, 9139861878)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_269_73_36.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 2 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_69_34, Koala7000.Anchor25QCert.RegularTail7040.tailRank_69_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_69_34.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (265980, 35959000, 12196624, 5791077820)
  | 1 => (265980, 35959000, 12196624, 5791077820)
  | 2 => (292950, 43883490, 13162380, 7923995520)
  | _ => (265980, 35959000, 12196624, 5791077820)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 3) (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_236_71_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_236_71_32.symm
  | 2, _ => groupStats_266_69_34.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 3 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 3 4 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p3

namespace p4
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 208684⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 258, 10, 520931, 990322, 16362289020, 14092999305, 0⟩, ⟨1, 206, 7, 990323, 1533701, 0, 0, 0⟩, ⟨2, 189, 2, 1533702, 6084920, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_89_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_89_41)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_89_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_89_41)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_89_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (519645, 88112584, 29946868, 17791370212)
  | 1 => (264660, 35647480, 12134628, 5717559100)
  | 2 => (264660, 35647480, 12134628, 5717559100)
  | _ => (519645, 88112584, 29946868, 17791370212)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 4) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_296_89_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_235_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_235_71_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 4 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 4 4 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p4

namespace p5
private def book : Nat → BankSpec
  | 0 => ⟨259, 70, 34, 3200000, 2329⟩
  | 1 => ⟨239, 75, 34, 3200000, 2329⟩
  | _ => ⟨259, 70, 34, 3200000, 2329⟩
private def bonds : List AQInterval := [⟨0, 220, 7, 652002, 1555492, 37293960375, 36479602215, 0⟩, ⟨1, 184, 2, 1555493, 6084920, 288970984796, 288698780310, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.TailLow7040.baseRank_70_34, Koala7000.Anchor25QCert.TailLow7040.tailRank_70_34)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.TailLow7040.baseRank_70_34, Koala7000.Anchor25QCert.TailLow7040.tailRank_70_34)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.TailLow7040.rank_eq_70_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (291375, 42692265, 13265280, 7515886035)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (291375, 42692265, 13265280, 7515886035)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.TailLow7040.groupStats_259_70_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_66_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_66_32)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_66_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_66_32)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_66_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (256410, 36683570, 11013112, 6325881100)
  | 1 => (263340, 35337280, 12072632, 5644662100)
  | _ => (256410, 36683570, 11013112, 6325881100)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 5) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_254_66_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_234_71_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 5 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 5 4 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p5

namespace p6
private def book : Nat → BankSpec
  | 0 => ⟨259, 70, 34, 3200000, 2329⟩
  | 1 => ⟨239, 75, 34, 3200000, 2329⟩
  | _ => ⟨259, 70, 34, 3200000, 2329⟩
private def bonds : List AQInterval := [⟨0, 225, 7, 783073, 1633958, 7725960375, 6915270495, 0⟩, ⟨1, 185, 2, 1633959, 6084920, 291458440463, 291185927376, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.TailLow7040.baseRank_70_34, Koala7000.Anchor25QCert.TailLow7040.tailRank_70_34)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.TailLow7040.baseRank_70_34, Koala7000.Anchor25QCert.TailLow7040.tailRank_70_34)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.TailLow7040.rank_eq_70_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (291375, 42692265, 13265280, 7515886035)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (291375, 42692265, 13265280, 7515886035)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.TailLow7040.groupStats_259_70_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_66_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_66_32)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_66_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_66_32)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_66_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (255255, 36390200, 10962501, 6251365120)
  | 1 => (262020, 35028400, 12010636, 5572384180)
  | _ => (255255, 36390200, 10962501, 6251365120)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 6) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_253_66_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_233_71_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 6 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 6 4 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p6

namespace p7
private def book : Nat → BankSpec
  | 0 => ⟨269, 73, 36, 3200000, 2342⟩
  | 1 => ⟨239, 75, 34, 3200000, 2342⟩
  | _ => ⟨269, 73, 36, 3200000, 2342⟩
private def bonds : List AQInterval := [⟨0, 236, 7, 914144, 1738584, 10155210538, 9522934046, 0⟩, ⟨1, 157, 1, 1738585, 6084920, 350351837565, 350243885325, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_36, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_36)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_36, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_36)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_36.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (328301, 49983300, 15593243, 9139861878)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (328301, 49983300, 15593243, 9139861878)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_269_73_36.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_69_34, Koala7000.Anchor25QCert.RegularTail7040.tailRank_69_34)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_69_34, Koala7000.Anchor25QCert.RegularTail7040.tailRank_69_34)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_69_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (287910, 42550410, 12931380, 7571389560)
  | 1 => (260700, 34720840, 11948640, 5500722700)
  | _ => (287910, 42550410, 12931380, 7571389560)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 7) (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_262_69_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_232_71_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 7 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 7 4 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p7

namespace p8
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 209036⟩
  | 1 => ⟨239, 75, 34, 3200000, 209034⟩
  | 2 => ⟨334, 98, 47, 4100000, 2033⟩
  | _ => ⟨239, 75, 34, 3200000, 209036⟩
private def bonds : List AQInterval := [⟨2, 300, 9, 1045215, 1587850, 62707175296, 60150495296, 0⟩, ⟨0, 183, 4, 1587851, 3480445, 120767341440, 120490910340, 0⟩, ⟨1, 206, 3, 3480446, 6084920, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.TailLow7040.baseRank_98_47, Koala7000.Anchor25QCert.TailLow7040.tailRank_98_47)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.TailLow7040.rank_eq_98_47.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (713856, 136182800, 45444048, 30994026128)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => groupStats_334_98_47.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_94_45, Koala7000.Anchor25QCert.UpperLow7040.tailRank_94_45)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_94_45.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (259380, 34414600, 11886644, 5429675020)
  | 1 => (259380, 34414600, 11886644, 5429675020)
  | 2 => (644000, 119663825, 39333450, 26566059725)
  | _ => (259380, 34414600, 11886644, 5429675020)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 8) (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_231_71_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_231_71_32.symm
  | 2, _ => groupStats_326_94_45.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 8 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 8 4 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p8

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨377, 112, 54, 4100000, 2089⟩
  | 1 => ⟨239, 75, 34, 3200000, 209048⟩
  | 2 => ⟨239, 75, 34, 3200000, 209038⟩
  | _ => ⟨377, 112, 54, 4100000, 2089⟩
private def bonds : List AQInterval := [⟨0, 347, 10, 1176286, 1706344, 77336051100, 73180348395, 0⟩, ⟨1, 185, 4, 1706345, 3615997, 95039353200, 94770782700, 0⟩, ⟨2, 208, 3, 3615998, 6084920, 0, 0, 0⟩]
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
  | 0 => (baseRank_108_52, tailRank_108_52)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (baseRank_108_52, tailRank_108_52)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => rank_eq_108_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (951615, 200028466, 66791342, 50153872652)
  | 1 => (258060, 34109680, 11824648, 5359238500)
  | 2 => (258060, 34109680, 11824648, 5359238500)
  | _ => (951615, 200028466, 66791342, 50153872652)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_368_108_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_230_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_230_71_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 9 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 9 4 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨346, 104, 50, 4100000, 2050⟩
  | 1 => ⟨239, 75, 34, 3200000, 139553⟩
  | 2 => ⟨239, 75, 34, 3200000, 209141⟩
  | _ => ⟨346, 104, 50, 4100000, 2050⟩
private def bonds : List AQInterval := [⟨0, 323, 9, 1307357, 1857329, 21929851835, 19883906380, 0⟩, ⟨1, 171, 3, 1857330, 3898966, 141743547975, 141546508935, 0⟩, ⟨2, 207, 3, 3898967, 6084920, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_104_50, Koala7000.Anchor25QCert.HighRoute7040.tailRank_104_50)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_104_50, Koala7000.Anchor25QCert.HighRoute7040.tailRank_104_50)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_104_50.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (827475, 164010220, 55881465, 38701983760)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (827475, 164010220, 55881465, 38701983760)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_346_104_50.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularHigh7040.baseRank_100_48, Koala7000.Anchor25QCert.RegularHigh7040.tailRank_100_48)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.RegularHigh7040.baseRank_100_48, Koala7000.Anchor25QCert.RegularHigh7040.tailRank_100_48)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularHigh7040.rank_eq_100_48.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (745339, 143286878, 48402788, 32823347956)
  | 1 => (256740, 33806080, 11762652, 5289410500)
  | 2 => (256740, 33806080, 11762652, 5289410500)
  | _ => (745339, 143286878, 48402788, 32823347956)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_336_100_48.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_229_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_229_71_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 10 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 4 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p10

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 209049⟩
  | 1 => ⟨239, 75, 34, 3200000, 209158⟩
  | 2 => ⟨384, 127, 62, 4200000, 1216⟩
  | 3 => ⟨384, 129, 62, 4200000, 1865⟩
  | _ => ⟨239, 75, 34, 3200000, 209049⟩
private def bonds : List AQInterval := [⟨2, 371, 10, 1569499, 1796070, 38147832030, 32837140798, 0⟩, ⟨3, 371, 10, 1796071, 2022642, 0, 0, 0⟩, ⟨0, 192, 4, 2022643, 4017903, 50495359080, 50234649180, 0⟩, ⟨1, 208, 3, 4017904, 6084920, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (baseRank_127_62, tailRank_127_62)
  | 3 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => rank_eq_127_62.symm
  | 3, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (1336797, 297666369, 110048421, 78258219039)
  | 3 => (1373022, 306366690, 114703302, 80603311488)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => groupStats_384_127_62.symm
  | 3, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 2 => (baseRank_123_60, tailRank_123_60)
  | 3 => (baseRank_125_60, tailRank_125_60)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 2, _ => rank_eq_123_60.symm
  | 3, _ => rank_eq_125_60.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (254100, 33202840, 11638660, 5151569500)
  | 1 => (254100, 33202840, 11638660, 5151569500)
  | 2 => (1216096, 262317568, 96949374, 66811059104)
  | 3 => (1250073, 270223778, 101179480, 68875647170)
  | _ => (254100, 33202840, 11638660, 5151569500)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_227_71_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_227_71_32.symm
  | 2, _ => groupStats_372_123_60.symm
  | 3, _ => groupStats_372_125_60.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 3101 3349 6084920 (384, 129, 62, 4200000) 12 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 4 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 2082⟩
  | 1 => ⟨239, 75, 34, 3200000, 93177⟩
  | 2 => ⟨239, 75, 34, 3200000, 209518⟩
  | _ => ⟨360, 122, 59, 4100000, 2082⟩
private def bonds : List AQInterval := [⟨0, 355, 9, 1700570, 2314667, 88901295209, 86032384237, 0⟩, ⟨1, 161, 2, 2314668, 5340946, 190079708940, 189940576320, 0⟩, ⟨2, 210, 3, 5340947, 6084920, 0, 0, 0⟩]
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
  | 0 => (baseRank_118_57, tailRank_118_57)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (baseRank_118_57, tailRank_118_57)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => rank_eq_118_57.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1039244, 209886833, 79379351, 49933019453)
  | 1 => (252780, 32903200, 11576664, 5083551220)
  | 2 => (252780, 32903200, 11576664, 5083551220)
  | _ => (1039244, 209886833, 79379351, 49933019453)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_347_118_57.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_226_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_226_71_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 13 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 4 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 3957⟩
  | 1 => ⟨239, 75, 34, 3200000, 2389⟩
  | _ => ⟨384, 129, 62, 4200000, 3957⟩
private def bonds : List AQInterval := [⟨0, 367, 9, 1831641, 2729719, 54272764665, 51077605842, 0⟩, ⟨1, 192, 2, 2729720, 6084920, 233663635440, 233489916180, 0⟩]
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
  | 0 => (baseRank_125_60, tailRank_125_60)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (baseRank_125_60, tailRank_125_60)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => rank_eq_125_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1242021, 267232460, 100510310, 67764370520)
  | 1 => (251460, 32604880, 11514668, 5016130900)
  | _ => (1242021, 267232460, 100510310, 67764370520)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_370_125_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_225_71_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 14 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 4 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 27689⟩
  | 1 => ⟨239, 75, 34, 3200000, 208792⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 27689⟩
private def bonds : List AQInterval := [⟨0, 374, 9, 1962712, 2426652, 95546042802, 90631202652, 0⟩, ⟨1, 229, 5, 2426653, 3281173, 0, 0, 0⟩, ⟨2, 210, 2, 3281174, 6084920, 235206000286, 235018133534, 0⟩]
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
  | 0 => (baseRank_125_60, tailRank_125_60)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (baseRank_125_60, tailRank_125_60)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => rank_eq_125_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1237995, 265742840, 100175725, 67213211120)
  | 1 => (250140, 32307880, 11452672, 4949305900)
  | 2 => (250140, 32307880, 11452672, 4949305900)
  | _ => (1237995, 265742840, 100175725, 67213211120)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_369_125_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_224_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_224_71_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 15 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 4 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨223, 83, 38, 3200000, 2306⟩
  | 1 => ⟨239, 75, 34, 3200000, 2306⟩
  | _ => ⟨223, 83, 38, 3200000, 2306⟩
private def bonds : List AQInterval := [⟨0, 225, 5, 2093783, 3283858, 20274072094, 19823778020, 0⟩, ⟨1, 177, 2, 3283859, 6084920, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_79_36, Koala7000.Anchor25QCert.RegularTail7040.tailRank_79_36)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_79_36, Koala7000.Anchor25QCert.RegularTail7040.tailRank_79_36)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_79_36.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (274318, 33585640, 13903712, 4798587794)
  | 1 => (248820, 32012200, 11390676, 4883073580)
  | _ => (274318, 33585640, 13903712, 4798587794)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_207_79_36.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_223_71_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 16 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 16 4 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 18640⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 208537⟩
  | _ => ⟨384, 129, 62, 4200000, 18640⟩
private def bonds : List AQInterval := [⟨0, 368, 8, 2224854, 2770684, 81527609949, 78744852741, 0⟩, ⟨1, 235, 4, 2770685, 3785631, 28575200579, 28254285232, 0⟩, ⟨2, 239, 3, 3785632, 6084920, 0, 0, 0⟩]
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
  | 0 => (baseRank_125_60, tailRank_125_60)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (baseRank_125_60, tailRank_125_60)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => rank_eq_125_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1229943, 262775678, 99506555, 66119809910)
  | 1 => (247500, 31717840, 11328680, 4817431300)
  | 2 => (247500, 31717840, 11328680, 4817431300)
  | _ => (1229943, 262775678, 99506555, 66119809910)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_367_125_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_222_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_222_71_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 17 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 4 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 208953⟩
  | 1 => ⟨239, 75, 34, 3200000, 208922⟩
  | 2 => ⟨305, 100, 47, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 208953⟩
private def bonds : List AQInterval := [⟨2, 297, 6, 2355925, 2853450, 18195811267, 17165826527, 0⟩, ⟨0, 200, 3, 2853451, 3853257, 96239486235, 96023581755, 0⟩, ⟨1, 197, 2, 3853258, 6084920, 134783656020, 134630374320, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (663552, 117216936, 42927440, 24474067704)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_96_45, Koala7000.Anchor25QCert.UpperLow7040.tailRank_96_45)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_96_45.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (246180, 31424800, 11266684, 4752376420)
  | 1 => (246180, 31424800, 11266684, 4752376420)
  | 2 => (574080, 95678206, 35620652, 18816449730)
  | _ => (246180, 31424800, 11266684, 4752376420)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_221_71_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_221_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_287_96_45.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 18 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 18 4 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | 1 => ⟨239, 75, 34, 3200000, 208927⟩
  | 2 => ⟨239, 75, 34, 3200000, 208969⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 211, 4, 2486996, 3063766, 11943222478, 11576094130, 0⟩, ⟨1, 205, 3, 3063767, 4179310, 59663490645, 59453874645, 0⟩, ⟨2, 198, 2, 4179311, 6084920, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_29)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_29)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_67_29.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (185445, 20698275, 7953050, 2717052975)
  | 1 => (244860, 31133080, 11204688, 4687906300)
  | 2 => (244860, 31133080, 11204688, 4687906300)
  | _ => (185445, 20698275, 7953050, 2717052975)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_191_67_29.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_220_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_220_71_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 19 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 19 4 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | 1 => ⟨239, 75, 34, 3200000, 208931⟩
  | 2 => ⟨239, 75, 34, 3200000, 208964⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 216, 4, 2618067, 3137348, 0, 0, 0⟩, ⟨1, 206, 3, 3137349, 4246335, 62447486235, 62235774075, 0⟩, ⟨2, 199, 2, 4246336, 6084920, 102911661900, 102764668680, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_29)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_29)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_67_29.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (184275, 20474805, 7901385, 2674370205)
  | 1 => (243540, 30842680, 11142692, 4624018300)
  | 2 => (243540, 30842680, 11142692, 4624018300)
  | _ => (184275, 20474805, 7901385, 2674370205)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_190_67_29.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_219_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_219_71_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 20 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 4 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 41330⟩
  | 1 => ⟨239, 75, 34, 3200000, 208745⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 41330⟩
private def bonds : List AQInterval := [⟨0, 368, 7, 2749138, 3406935, 0, 0, 0⟩, ⟨1, 240, 4, 3406936, 4719599, 0, 0, 0⟩, ⟨2, 245, 3, 4719600, 6084920, 0, 0, 0⟩]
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
  | 0 => (baseRank_125_60, tailRank_125_60)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (baseRank_125_60, tailRank_125_60)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => rank_eq_125_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1213839, 256889666, 98168215, 63968452394)
  | 1 => (242220, 30553600, 11080696, 4560709780)
  | 2 => (242220, 30553600, 11080696, 4560709780)
  | _ => (1213839, 256889666, 98168215, 63968452394)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_363_125_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_218_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_218_71_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 21 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 4 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 61735⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 209026⟩
  | _ => ⟨384, 129, 62, 4200000, 61735⟩
private def bonds : List AQInterval := [⟨0, 374, 7, 2880209, 3721683, 0, 0, 0⟩, ⟨1, 232, 3, 3721684, 5320819, 39167486830, 38808096578, 0⟩, ⟨2, 267, 4, 5320820, 6084920, 0, 0, 0⟩]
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
  | 0 => (baseRank_125_60, tailRank_125_60)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (baseRank_125_60, tailRank_125_60)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => rank_eq_125_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1209813, 255428228, 97833630, 63437950400)
  | 1 => (240900, 30265840, 11018700, 4497978100)
  | 2 => (240900, 30265840, 11018700, 4497978100)
  | _ => (1209813, 255428228, 97833630, 63437950400)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_362_125_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_217_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_217_71_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 22 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 4 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 139298⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 237, 4, 3011280, 3655492, 1724012218, 1411048781, 0⟩, ⟨1, 243, 4, 3655493, 4932156, 0, 0, 0⟩, ⟨0, 263, 3, 4932157, 6084920, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (239580, 29979400, 10956704, 4435820620)
  | 1 => (239580, 29979400, 10956704, 4435820620)
  | _ => (239580, 29979400, 10956704, 4435820620)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_216_71_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_216_71_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 23 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 4 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 61754⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 61754⟩
private def bonds : List AQInterval := [⟨0, 363, 6, 3142351, 3834273, 183921413463, 181924372850, 0⟩, ⟨1, 228, 3, 3834274, 5198810, 0, 0, 0⟩, ⟨1, 264, 3, 5198811, 6084920, 0, 0, 0⟩]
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
  | 0 => (baseRank_125_60, tailRank_125_60)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (baseRank_125_60, tailRank_125_60)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => rank_eq_125_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1201761, 252517430, 97164460, 62385694910)
  | 1 => (238260, 29694280, 10894708, 4374234700)
  | _ => (1201761, 252517430, 97164460, 62385694910)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_360_125_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_215_71_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 24 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 4 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 92394⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 208768⟩
  | _ => ⟨384, 129, 62, 4200000, 92394⟩
private def bonds : List AQInterval := [⟨0, 365, 6, 3273422, 3794789, 24342516241, 22401362509, 0⟩, ⟨1, 239, 3, 3794790, 5037537, 53154593911, 52907382011, 0⟩, ⟨2, 247, 3, 5037538, 6084920, 0, 0, 0⟩]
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
  | 0 => (baseRank_125_60, tailRank_125_60)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (baseRank_125_60, tailRank_125_60)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => rank_eq_125_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1197735, 251068070, 96829875, 61863925310)
  | 1 => (236940, 29410480, 10832712, 4313217700)
  | 2 => (236940, 29410480, 10832712, 4313217700)
  | _ => (1197735, 251068070, 96829875, 61863925310)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_359_125_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_214_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_214_71_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 25 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 4 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p25

namespace p26
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | 1 => ⟨239, 75, 34, 3200000, 209169⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 214, 3, 3404493, 4456189, 21769126681, 21578518247, 0⟩, ⟨1, 165, 1, 4456190, 6084920, 197423847855, 197338953375, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_29)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_29)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_67_29.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (177255, 19158555, 7591395, 2427552855)
  | 1 => (235620, 29128000, 10770716, 4252766980)
  | _ => (177255, 19158555, 7591395, 2427552855)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 26) (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_184_67_29.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_213_71_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 26 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 26 4 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p26

namespace p27
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | 1 => ⟨239, 75, 34, 3200000, 208949⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 218, 3, 3535564, 4619297, 17168288812, 16891923889, 0⟩, ⟨1, 204, 2, 4619298, 6084920, 80831658960, 80686237860, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_29)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_29)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_67_29.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (176085, 18943275, 7539730, 2387941335)
  | 1 => (234300, 28846840, 10708720, 4192879900)
  | _ => (176085, 18943275, 7539730, 2387941335)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 27) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_183_67_29.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_212_71_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 27 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 27 4 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p27

namespace p28
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 208636⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 228, 3, 3666635, 4475110, 47679428915, 47446792870, 0⟩, ⟨1, 245, 3, 4475111, 6084920, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (232980, 28567000, 10646724, 4133553820)
  | 1 => (232980, 28567000, 10646724, 4133553820)
  | _ => (232980, 28567000, 10646724, 4133553820)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 28) (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_211_71_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_211_71_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 28 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 28 4 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p28

namespace p29
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 208641⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 231, 3, 3797706, 4731450, 30783428915, 30552889030, 0⟩, ⟨1, 249, 3, 4731451, 6084920, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (231660, 28288480, 10584728, 4074786100)
  | 1 => (231660, 28288480, 10584728, 4074786100)
  | _ => (231660, 28288480, 10584728, 4074786100)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 29) (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_210_71_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_210_71_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 29 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 29 4 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p29

namespace p30
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 208687⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 236, 3, 3928777, 4944851, 43602606975, 43361766528, 0⟩, ⟨1, 250, 3, 4944852, 6084920, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (230340, 28011280, 10522732, 4016574100)
  | 1 => (230340, 28011280, 10522732, 4016574100)
  | _ => (230340, 28011280, 10522732, 4016574100)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 30) (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_209_71_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_209_71_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 30 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 30 4 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p30

namespace p31
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 208736⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 240, 3, 4059848, 5110020, 29215402610, 28974614170, 0⟩, ⟨1, 250, 3, 5110021, 6084920, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (229020, 27735400, 10460736, 3958915180)
  | 1 => (229020, 27735400, 10460736, 3958915180)
  | _ => (229020, 27735400, 10460736, 3958915180)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 31) (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_208_71_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_208_71_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 31 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 31 4 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 208756⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 244, 3, 4190919, 5236239, 14799398255, 14558669365, 0⟩, ⟨1, 251, 3, 5236240, 6084920, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (227700, 27460840, 10398740, 3901806700)
  | 1 => (227700, 27460840, 10398740, 3901806700)
  | _ => (227700, 27460840, 10398740, 3901806700)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 32) (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_207_71_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_207_71_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 32 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 32 4 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p32

namespace p33
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 208780⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 248, 3, 4321990, 5316815, 351393911, 110732908, 0⟩, ⟨1, 251, 3, 5316816, 6084920, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (226380, 27187600, 10336744, 3845246020)
  | 1 => (226380, 27187600, 10336744, 3845246020)
  | _ => (226380, 27187600, 10336744, 3845246020)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 33) (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_206_71_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_206_71_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 33 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 33 4 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p33

namespace p34
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 208765⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 251, 3, 4453061, 5325589, 6645780955, 6399195521, 0⟩, ⟨1, 252, 3, 5325590, 6084920, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (225060, 26915680, 10274748, 3789230500)
  | 1 => (225060, 26915680, 10274748, 3789230500)
  | _ => (225060, 26915680, 10274748, 3789230500)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 34) (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_205_71_32.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_205_71_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 34 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 34 4 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p34

namespace p35
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 92953⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 254, 3, 4584132, 5284988, 0, 0, 0⟩, ⟨1, 252, 3, 5284989, 6084920, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (223740, 26645080, 10212752, 3733757500)
  | 1 => (223740, 26645080, 10212752, 3733757500)
  | _ => (223740, 26645080, 10212752, 3733757500)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 35) (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_204_71_32.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_204_71_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 35 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 35 4 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p35

namespace p36
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 207527⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 207527⟩
private def bonds : List AQInterval := [⟨0, 345, 4, 4715203, 5777006, 129210001200, 128007263895, 0⟩, ⟨1, 241, 2, 5777007, 6084920, 66898791610, 66728361098, 0⟩]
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
  | 0 => (baseRank_125_60, tailRank_125_60)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (baseRank_125_60, tailRank_125_60)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => rank_eq_125_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1153449, 235390826, 93149440, 56313738074)
  | 1 => (222420, 26375800, 10150756, 3678824380)
  | _ => (1153449, 235390826, 93149440, 56313738074)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 36) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_348_125_60.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_203_71_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 36 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 36 4 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p36

namespace p37
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 61896⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 61896⟩
private def bonds : List AQInterval := [⟨0, 339, 4, 4846274, 6084920, 0, 0, 0⟩]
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
  | 0 => (baseRank_125_60, tailRank_125_60)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (baseRank_125_60, tailRank_125_60)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => rank_eq_125_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1149423, 233989778, 92814855, 55826173370)
  | 1 => (221100, 26107840, 10088760, 3624428500)
  | _ => (1149423, 233989778, 92814855, 55826173370)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 37) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_347_125_60.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_202_71_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 37 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 37 4 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p37

namespace p38
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 219, 2, 4977345, 6084920, 91122826620, 90963289788, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (219780, 25841200, 10026764, 3570567220)
  | _ => (219780, 25841200, 10026764, 3570567220)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 38) (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_201_71_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 3101 3349 6084920 (384, 129, 62, 4200000) 38 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 38 4 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p38

namespace p39
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 223, 2, 5108416, 6084920, 84732420744, 84571343949, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (218460, 25575880, 9964768, 3517237900)
  | _ => (218460, 25575880, 9964768, 3517237900)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 39) (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_200_71_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 3101 3349 6084920 (384, 129, 62, 4200000) 39 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 39 4 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p39

namespace p40
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 227, 2, 5239487, 6084920, 78242814877, 78080213999, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (217140, 25311880, 9902772, 3464437900)
  | _ => (217140, 25311880, 9902772, 3464437900)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 40) (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_199_71_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 3101 3349 6084920 (384, 129, 62, 4200000) 40 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 40 4 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p40

namespace p41
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 231, 2, 5370558, 6084920, 89846003193, 89677324245, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (215820, 25049200, 9840776, 3412164580)
  | _ => (215820, 25049200, 9840776, 3412164580)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 41) (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_198_71_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 3101 3349 6084920 (384, 129, 62, 4200000) 41 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 41 4 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p41

namespace p42
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 232, 2, 5501629, 6084920, 74258806106, 74093217406, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (214500, 24787840, 9778780, 3360415300)
  | _ => (214500, 24787840, 9778780, 3360415300)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 42) (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_197_71_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 3101 3349 6084920 (384, 129, 62, 4200000) 42 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 42 4 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p42

namespace p43
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 238, 2, 5632700, 6084920, 73036394494, 72866347484, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (213180, 24527800, 9716784, 3309187420)
  | _ => (213180, 24527800, 9716784, 3309187420)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 43) (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_196_71_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 3101 3349 6084920 (384, 129, 62, 4200000) 43 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 43 4 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p43

namespace p44
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 239, 2, 5763771, 6084920, 57554797386, 57387819186, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (211860, 24269080, 9654788, 3258478300)
  | _ => (211860, 24269080, 9654788, 3258478300)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 44) (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_195_71_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 3101 3349 6084920 (384, 129, 62, 4200000) 44 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 44 4 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p44

theorem choose (d : Nat) (hd : 4 - 2 ≤ d) (hdHi : d ≤ 44)
    (hLive : lamStartExact d 4 3101 3349 ≤ 6084920) (hReg : Regular d 4 2) : HasBook d 4 2 := by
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
  | 11 => exact False.elim (hReg.2 (by decide))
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

end R4H2

end Koala7000.Anchor25QCert.LateHighRegular7040

end BundlePiece4
