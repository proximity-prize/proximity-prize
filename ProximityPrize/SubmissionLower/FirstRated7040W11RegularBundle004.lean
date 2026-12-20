import ProximityPrize.SubmissionLower.FirstRated7040W11RegularBundle003
import ProximityPrize.SubmissionLower.FirstRated7040HighRouteCacheBundle000
import ProximityPrize.SubmissionLower.FirstRated7040RegularHighCacheBundle004
import ProximityPrize.SubmissionLower.FirstRated7040RegularTailCacheBundle002
import ProximityPrize.SubmissionLower.FirstRated7040RegularTailCacheBundle004
import ProximityPrize.SubmissionLower.FirstRated7040RegularTailCacheBundle006
import ProximityPrize.SubmissionLower.FirstRated7040TailLowCacheBundle000
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle000
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle001
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle003
import ProximityPrize.SubmissionLower.FirstRated7040W11RegularCacheBundle000
import ProximityPrize.SubmissionLower.FirstRated7040W11RegularCacheBundle001
import ProximityPrize.SubmissionLower.FirstRated7040W11RegularCacheBundle002
import ProximityPrize.SubmissionLower.FirstRated7040W11RegularCacheBundle004
import ProximityPrize.SubmissionLower.FirstRated7040W11RegularCacheBundle005
import ProximityPrize.SubmissionLower.FirstRated7040W11RegularCacheBundle007
import ProximityPrize.SubmissionLower.FirstRated7040W11RegularCacheBundle008
import ProximityPrize.SubmissionLower.FirstRated7040W11RegularCore
import ProximityPrize.SubmissionLower.FirstRated7040RegularTailCacheBundle001
import ProximityPrize.SubmissionLower.FirstRated7040RegularTailCacheBundle005
import ProximityPrize.SubmissionLower.FirstRated7040TailLowCacheBundle001
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle002
import ProximityPrize.SubmissionLower.FirstRated7040W11RegularCacheBundle003
import ProximityPrize.SubmissionLower.FirstRated7040W11RegularCacheBundle006
import ProximityPrize.SubmissionLower.FirstRated7040RegularHighCacheBundle002
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle004
import ProximityPrize.SubmissionLower.FirstRated7040RegularHighCacheBundle003

section BundlePiece0

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.W11Regular7040

namespace R4H2

namespace p2
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 241059⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 246, 11, 259238, 695711, 4221356206, 1726846749, 0⟩, ⟨1, 197, 8, 695712, 1181438, 0, 0, 0⟩, ⟨2, 186, 2, 1181439, 5601749, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 2 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 2 4 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p2

namespace p3
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 241013⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 249, 10, 390309, 824785, 80946023298, 78668721164, 0⟩, ⟨1, 205, 8, 824786, 1314821, 0, 0, 0⟩, ⟨2, 188, 2, 1314822, 5601749, 0, 0, 0⟩]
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
  | 0 => (521703, 88723810, 30068297, 17972904334)
  | 1 => (265980, 35959000, 12196624, 5791077820)
  | 2 => (265980, 35959000, 12196624, 5791077820)
  | _ => (521703, 88723810, 30068297, 17972904334)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 3) (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_297_89_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_236_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_236_71_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 3 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 3 4 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p3

namespace p4
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 4489⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 258, 10, 521380, 990322, 5779507798, 3511531009, 0⟩, ⟨1, 204, 8, 990323, 1533701, 0, 0, 0⟩, ⟨2, 189, 2, 1533702, 5601749, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 4 4 2 bonds = true :=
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
private def bonds : List AQInterval := [⟨0, 220, 7, 652451, 1555492, 20809582881, 19997269814, 0⟩, ⟨1, 184, 2, 1555493, 5601749, 294472745623, 294199858574, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 5 4 2 bonds = true :=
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
private def bonds : List AQInterval := [⟨0, 225, 7, 783522, 1633958, 1090326229, 280459583, 0⟩, ⟨1, 185, 2, 1633959, 5601749, 297570355709, 297297084363, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 6 4 2 bonds = true :=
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
private def bonds : List AQInterval := [⟨0, 236, 7, 914593, 1738584, 8118727071, 7205371077, 0⟩, ⟨1, 157, 1, 1738585, 5601749, 350351837565, 350243885325, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 7 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 7 4 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p7

namespace p8
private def book : Nat → BankSpec
  | 0 => ⟨334, 99, 47, 4100000, 2033⟩
  | 1 => ⟨239, 75, 34, 3200000, 241438⟩
  | 2 => ⟨239, 75, 34, 3200000, 241434⟩
  | _ => ⟨334, 99, 47, 4100000, 2033⟩
private def bonds : List AQInterval := [⟨0, 300, 9, 1045664, 1587850, 62954087114, 60352877907, 0⟩, ⟨1, 183, 4, 1587851, 3480445, 120767341440, 120490910340, 0⟩, ⟨2, 206, 3, 3480446, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_99_47, Koala7000.Anchor25QCert.HighRoute7040.tailRank_99_47)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_99_47, Koala7000.Anchor25QCert.HighRoute7040.tailRank_99_47)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_99_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (726312, 138728560, 46677192, 31585420808)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (726312, 138728560, 46677192, 31585420808)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_334_99_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_95_45, Koala7000.Anchor25QCert.UpperLow7040.tailRank_95_45)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_95_45, Koala7000.Anchor25QCert.UpperLow7040.tailRank_95_45)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_95_45.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (655707, 121992391, 40445615, 27093438271)
  | 1 => (259380, 34414600, 11886644, 5429675020)
  | 2 => (259380, 34414600, 11886644, 5429675020)
  | _ => (655707, 121992391, 40445615, 27093438271)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 8) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_326_95_45.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_231_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_231_71_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 8 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 8 4 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p8

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨377, 112, 54, 4100000, 2089⟩
  | 1 => ⟨239, 75, 34, 3200000, 241451⟩
  | 2 => ⟨239, 75, 34, 3200000, 241440⟩
  | _ => ⟨377, 112, 54, 4100000, 2089⟩
private def bonds : List AQInterval := [⟨0, 347, 10, 1176735, 1706344, 55768700012, 51615085657, 0⟩, ⟨1, 185, 4, 1706345, 3615997, 95039353200, 94770782700, 0⟩, ⟨2, 208, 3, 3615998, 5601749, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 9 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 9 4 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨346, 104, 50, 4100000, 2050⟩
  | 1 => ⟨239, 75, 34, 3200000, 161167⟩
  | 2 => ⟨239, 75, 34, 3200000, 241558⟩
  | _ => ⟨346, 104, 50, 4100000, 2050⟩
private def bonds : List AQInterval := [⟨0, 323, 9, 1307806, 1857329, 12006934289, 9049202770, 0⟩, ⟨1, 171, 3, 1857330, 3898966, 141743547975, 141546508935, 0⟩, ⟨2, 207, 3, 3898967, 5601749, 0, 0, 0⟩]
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
  | 0, _ => groupStats_346_104_50.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_100_48, tailRank_100_48)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (baseRank_100_48, tailRank_100_48)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => rank_eq_100_48.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (745339, 143286878, 48402788, 32823347956)
  | 1 => (256740, 33806080, 11762652, 5289410500)
  | 2 => (256740, 33806080, 11762652, 5289410500)
  | _ => (745339, 143286878, 48402788, 32823347956)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_336_100_48.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_229_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_229_71_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 10 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 4 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨384, 123, 57, 4200000, 507⟩
  | 1 => ⟨255, 80, 36, 3200000, 2335⟩
  | 2 => ⟨239, 75, 34, 3200000, 2335⟩
  | _ => ⟨384, 123, 57, 4200000, 507⟩
private def bonds : List AQInterval := [⟨0, 367, 10, 1438877, 1596591, 4670218540, 1262936662, 0⟩, ⟨1, 235, 6, 1596592, 2462155, 5437362897, 4580025576, 0⟩, ⟨2, 191, 2, 2462156, 5601749, 268799626620, 268618046760, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_123_57, tailRank_123_57)
  | 1 => (baseRank_80_36, tailRank_80_36)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_123_57, tailRank_123_57)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_123_57.symm
  | 1, _ => rank_eq_80_36.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1257121, 278752495, 100081813, 73183466113)
  | 1 => (359640, 52811580, 18566304, 9204077820)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1257121, 278752495, 100081813, 73183466113)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_123_57.symm
  | 1, _ => groupStats_255_80_36.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_119_55, tailRank_119_55)
  | 1 => (baseRank_76_34, tailRank_76_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (baseRank_119_55, tailRank_119_55)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => rank_eq_119_55.symm
  | 1, _ => rank_eq_76_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1144780, 246442560, 88161360, 62838639500)
  | 1 => (311535, 43733795, 15271165, 7291566975)
  | 2 => (255420, 33503800, 11700656, 5220188380)
  | _ => (1144780, 246442560, 88161360, 62838639500)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_373_119_55.symm
  | 1, _ => groupStats_244_76_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_228_71_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 11 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 4 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 21437⟩
  | 1 => ⟨239, 75, 34, 3200000, 241452⟩
  | 2 => ⟨239, 75, 34, 3200000, 241578⟩
  | _ => ⟨384, 128, 62, 4200000, 21437⟩
private def bonds : List AQInterval := [⟨0, 366, 10, 1569948, 2022642, 62377450590, 56992437385, 0⟩, ⟨1, 192, 4, 2022643, 4017903, 50495359080, 50234649180, 0⟩, ⟨2, 208, 3, 4017904, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_124_60, tailRank_124_60)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (baseRank_124_60, tailRank_124_60)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => rank_eq_124_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1233115, 266273540, 99059730, 67843632090)
  | 1 => (254100, 33202840, 11638660, 5151569500)
  | 2 => (254100, 33202840, 11638660, 5151569500)
  | _ => (1233115, 266273540, 99059730, 67843632090)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_372_124_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_227_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_227_71_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 12 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 4 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 6711⟩
  | 1 => ⟨239, 75, 34, 3200000, 107592⟩
  | 2 => ⟨239, 75, 34, 3200000, 241994⟩
  | _ => ⟨384, 128, 62, 4200000, 6711⟩
private def bonds : List AQInterval := [⟨0, 364, 9, 1701019, 2314667, 249312239481, 246048946724, 0⟩, ⟨1, 161, 2, 2314668, 5340946, 190079708940, 189940576320, 0⟩, ⟨2, 210, 3, 5340947, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_124_60, tailRank_124_60)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (baseRank_124_60, tailRank_124_60)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => rank_eq_124_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1229150, 264798560, 98732770, 67294939530)
  | 1 => (252780, 32903200, 11576664, 5083551220)
  | 2 => (252780, 32903200, 11576664, 5083551220)
  | _ => (1229150, 264798560, 98732770, 67294939530)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_371_124_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_226_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_226_71_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 13 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 4 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 9816⟩
  | 1 => ⟨239, 75, 34, 3200000, 2389⟩
  | _ => ⟨384, 128, 62, 4200000, 9816⟩
private def bonds : List AQInterval := [⟨0, 364, 9, 1832090, 2729719, 21357576081, 18249460699, 0⟩, ⟨1, 192, 2, 2729720, 5601749, 233663635440, 233489916180, 0⟩]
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
  | 0 => (baseRank_124_60, tailRank_124_60)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (baseRank_124_60, tailRank_124_60)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => rank_eq_124_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1225185, 263327545, 98405810, 66749192965)
  | 1 => (251460, 32604880, 11514668, 5016130900)
  | _ => (1225185, 263327545, 98405810, 66749192965)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_370_124_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_225_71_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 14 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 4 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 31917⟩
  | 1 => ⟨239, 75, 34, 3200000, 6571⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 128, 62, 4200000, 31917⟩
private def bonds : List AQInterval := [⟨0, 371, 9, 1963161, 2426652, 65843713854, 62627289329, 0⟩, ⟨1, 241, 5, 2426653, 3281173, 0, 0, 0⟩, ⟨2, 210, 2, 3281174, 5601749, 235206000286, 235018133534, 0⟩]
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
  | 0 => (baseRank_124_60, tailRank_124_60)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (baseRank_124_60, tailRank_124_60)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => rank_eq_124_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1221220, 261860495, 98078850, 66206384465)
  | 1 => (250140, 32307880, 11452672, 4949305900)
  | 2 => (250140, 32307880, 11452672, 4949305900)
  | _ => (1221220, 261860495, 98078850, 66206384465)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_369_124_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_224_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_224_71_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 15 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 4 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨223, 83, 38, 3200000, 2306⟩
  | 1 => ⟨239, 75, 34, 3200000, 241586⟩
  | _ => ⟨223, 83, 38, 3200000, 2306⟩
private def bonds : List AQInterval := [⟨0, 225, 5, 2094232, 3283858, 4522984197, 3872523936, 0⟩, ⟨1, 177, 2, 3283859, 5601749, 127103697180, 126967708800, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 16 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 16 4 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 9821⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 128, 62, 4200000, 9821⟩
private def bonds : List AQInterval := [⟨0, 365, 8, 2225303, 2770684, 47864796322, 45159211150, 0⟩, ⟨1, 235, 4, 2770685, 3785631, 28575200579, 28254285232, 0⟩, ⟨1, 239, 3, 3785632, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_124_60, tailRank_124_60)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (baseRank_124_60, tailRank_124_60)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => rank_eq_124_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1213290, 258938290, 97424930, 65129549940)
  | 1 => (247500, 31717840, 11328680, 4817431300)
  | _ => (1213290, 258938290, 97424930, 65129549940)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_367_124_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_222_71_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 17 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 4 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | 1 => ⟨239, 75, 34, 3200000, 241342⟩
  | 2 => ⟨239, 75, 34, 3200000, 241305⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 205, 4, 2356374, 2853450, 6932922145, 6566415387, 0⟩, ⟨1, 200, 3, 2853451, 3853257, 96239486235, 96023581755, 0⟩, ⟨2, 197, 2, 3853258, 5601749, 134783656020, 134630374320, 0⟩]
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
  | 0 => (186615, 20922915, 8004715, 2760183855)
  | 1 => (246180, 31424800, 11266684, 4752376420)
  | 2 => (246180, 31424800, 11266684, 4752376420)
  | _ => (186615, 20922915, 8004715, 2760183855)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_192_67_29.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_221_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_221_71_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 18 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 18 4 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | 1 => ⟨239, 75, 34, 3200000, 241311⟩
  | 2 => ⟨239, 75, 34, 3200000, 241360⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 211, 4, 2487445, 3063766, 0, 0, 0⟩, ⟨1, 205, 3, 3063767, 4179310, 59663490645, 59453874645, 0⟩, ⟨2, 198, 2, 4179311, 5601749, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 19 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 19 4 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | 1 => ⟨239, 75, 34, 3200000, 241316⟩
  | 2 => ⟨239, 75, 34, 3200000, 241354⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 216, 4, 2618516, 3137348, 0, 0, 0⟩, ⟨1, 206, 3, 3137349, 4246335, 62447486235, 62235774075, 0⟩, ⟨2, 199, 2, 4246336, 5601749, 102911661900, 102764668680, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 20 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 4 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 47668⟩
  | 1 => ⟨239, 75, 34, 3200000, 241101⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 128, 62, 4200000, 47668⟩
private def bonds : List AQInterval := [⟨0, 368, 7, 2749587, 3406935, 0, 0, 0⟩, ⟨1, 240, 4, 3406936, 4719599, 0, 0, 0⟩, ⟨2, 245, 3, 4719600, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_124_60, tailRank_124_60)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (baseRank_124_60, tailRank_124_60)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => rank_eq_124_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1197430, 253141460, 96117090, 63010788750)
  | 1 => (242220, 30553600, 11080696, 4560709780)
  | 2 => (242220, 30553600, 11080696, 4560709780)
  | _ => (1197430, 253141460, 96117090, 63010788750)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_363_124_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_218_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_218_71_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 21 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 4 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 6572⟩
  | 1 => ⟨239, 75, 34, 3200000, 240982⟩
  | 2 => ⟨239, 75, 34, 3200000, 241425⟩
  | _ => ⟨239, 75, 34, 3200000, 6572⟩
private def bonds : List AQInterval := [⟨0, 236, 4, 2880658, 3721683, 0, 0, 0⟩, ⟨1, 232, 3, 3721684, 5320819, 59234611349, 58993568035, 0⟩, ⟨2, 267, 4, 5320820, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (240900, 30265840, 11018700, 4497978100)
  | 1 => (240900, 30265840, 11018700, 4497978100)
  | 2 => (240900, 30265840, 11018700, 4497978100)
  | _ => (240900, 30265840, 11018700, 4497978100)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_217_71_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_217_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_217_71_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 22 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 4 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 14399⟩
  | 1 => ⟨239, 75, 34, 3200000, 241153⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 14399⟩
private def bonds : List AQInterval := [⟨0, 236, 4, 3011729, 3655492, 0, 0, 0⟩, ⟨1, 243, 4, 3655493, 4932156, 0, 0, 0⟩, ⟨2, 263, 3, 4932157, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (239580, 29979400, 10956704, 4435820620)
  | 1 => (239580, 29979400, 10956704, 4435820620)
  | 2 => (239580, 29979400, 10956704, 4435820620)
  | _ => (239580, 29979400, 10956704, 4435820620)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_216_71_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_216_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_216_71_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 23 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 4 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 106640⟩
  | 1 => ⟨239, 75, 34, 3200000, 241104⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 128, 62, 4200000, 106640⟩
private def bonds : List AQInterval := [⟨0, 363, 6, 3142800, 3834273, 177041874114, 175069562234, 0⟩, ⟨1, 228, 3, 3834274, 5198810, 22703442135, 22479153015, 0⟩, ⟨2, 264, 3, 5198811, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_124_60, tailRank_124_60)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (baseRank_124_60, tailRank_124_60)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => rank_eq_124_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1185535, 248835470, 95136210, 61452012440)
  | 1 => (238260, 29694280, 10894708, 4374234700)
  | 2 => (238260, 29694280, 10894708, 4374234700)
  | _ => (1185535, 248835470, 95136210, 61452012440)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_360_124_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_215_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_215_71_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 24 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 4 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 106662⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 128, 62, 4200000, 106662⟩
private def bonds : List AQInterval := [⟨0, 365, 6, 3273871, 3794789, 19974575397, 18057319477, 0⟩, ⟨1, 239, 3, 3794790, 5037537, 53154593911, 52907382011, 0⟩, ⟨1, 247, 3, 5037538, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_124_60, tailRank_124_60)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (baseRank_124_60, tailRank_124_60)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => rank_eq_124_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1181570, 247408070, 94809250, 60938148440)
  | 1 => (236940, 29410480, 10832712, 4313217700)
  | _ => (1181570, 247408070, 94809250, 60938148440)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_359_124_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_214_71_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 25 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 4 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p25

namespace p26
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | 1 => ⟨239, 75, 34, 3200000, 241590⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 214, 3, 3404942, 4456189, 7411535798, 7136381322, 0⟩, ⟨1, 165, 1, 4456190, 5601749, 197423847855, 197338953375, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 26 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 26 4 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p26

namespace p27
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | 1 => ⟨239, 75, 34, 3200000, 241337⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 218, 3, 3536013, 4619297, 3290014836, 3015371687, 0⟩, ⟨1, 204, 2, 4619298, 5601749, 80831658960, 80686237860, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 27 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 27 4 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p27

namespace p28
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 231, 3, 3667084, 4475110, 55653815731, 55414956314, 0⟩, ⟨0, 245, 3, 4475111, 5601749, 0, 0, 0⟩]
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
  | 0 => (232980, 28567000, 10646724, 4133553820)
  | _ => (232980, 28567000, 10646724, 4133553820)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 28) (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_211_71_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 28 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 28 4 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p28

namespace p29
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 231, 3, 3798155, 4731450, 30783428915, 30552889030, 0⟩, ⟨0, 249, 3, 4731451, 5601749, 0, 0, 0⟩]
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
  | 0 => (231660, 28288480, 10584728, 4074786100)
  | _ => (231660, 28288480, 10584728, 4074786100)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 29) (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_210_71_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 29 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 29 4 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p29

namespace p30
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 236, 3, 3929226, 4944851, 43602606975, 43361766528, 0⟩, ⟨0, 250, 3, 4944852, 5601749, 0, 0, 0⟩]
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
  | 0 => (230340, 28011280, 10522732, 4016574100)
  | _ => (230340, 28011280, 10522732, 4016574100)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 30) (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_209_71_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 30 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 30 4 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p30

namespace p31
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 240, 3, 4060297, 5110020, 29215402610, 28974614170, 0⟩, ⟨0, 250, 3, 5110021, 5601749, 0, 0, 0⟩]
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
  | 0 => (229020, 27735400, 10460736, 3958915180)
  | _ => (229020, 27735400, 10460736, 3958915180)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 31) (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_208_71_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 31 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 31 4 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 244, 3, 4191368, 5236239, 14799398255, 14558669365, 0⟩, ⟨0, 251, 3, 5236240, 5601749, 0, 0, 0⟩]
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
  | 0 => (227700, 27460840, 10398740, 3901806700)
  | _ => (227700, 27460840, 10398740, 3901806700)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 32) (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_207_71_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 32 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 32 4 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p32

namespace p33
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 248, 3, 4322439, 5316815, 351393911, 110732908, 0⟩, ⟨0, 251, 3, 5316816, 5601749, 0, 0, 0⟩]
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
  | 0 => (226380, 27187600, 10336744, 3845246020)
  | _ => (226380, 27187600, 10336744, 3845246020)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 33) (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_206_71_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 33 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 33 4 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p33

namespace p34
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 251, 3, 4453510, 5325589, 6645780955, 6399195521, 0⟩, ⟨0, 252, 3, 5325590, 5601749, 0, 0, 0⟩]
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
  | 0 => (225060, 26915680, 10274748, 3789230500)
  | _ => (225060, 26915680, 10274748, 3789230500)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 34) (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_205_71_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 34 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 34 4 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p34

namespace p35
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 254, 3, 4584581, 5284988, 0, 0, 0⟩, ⟨0, 252, 3, 5284989, 5601749, 0, 0, 0⟩]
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
  | 0 => (223740, 26645080, 10212752, 3733757500)
  | _ => (223740, 26645080, 10212752, 3733757500)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 35) (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_204_71_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 35 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 35 4 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p35

namespace p36
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 159953⟩
  | _ => ⟨384, 128, 62, 4200000, 159953⟩
private def bonds : List AQInterval := [⟨0, 345, 4, 4715652, 5601749, 127815636858, 126627187583, 0⟩]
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
  | 0 => (baseRank_124_60, tailRank_124_60)
  | _ => (baseRank_124_60, tailRank_124_60)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => rank_eq_124_60.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1137955, 231968360, 91212690, 55472054950)
  | _ => (1137955, 231968360, 91212690, 55472054950)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 36) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_348_124_60.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 36 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 36 4 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p36

namespace p37
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 71428⟩
  | _ => ⟨384, 128, 62, 4200000, 71428⟩
private def bonds : List AQInterval := [⟨0, 339, 4, 4846723, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_124_60, tailRank_124_60)
  | _ => (baseRank_124_60, tailRank_124_60)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => rank_eq_124_60.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1133990, 230588540, 90885730, 54991877590)
  | _ => (1133990, 230588540, 90885730, 54991877590)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 37) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_347_124_60.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 37 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 37 4 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p37

namespace p38
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 219, 2, 4977794, 5601749, 91122826620, 90963289788, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 38 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 38 4 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p38

namespace p39
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 223, 2, 5108865, 5601749, 84732420744, 84571343949, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 39 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 39 4 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p39

namespace p40
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 227, 2, 5239936, 5601749, 78242814877, 78080213999, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 40 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 40 4 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p40

namespace p41
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 231, 2, 5371007, 5601749, 89846003193, 89677324245, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 41 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 41 4 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p41

theorem choose (d : Nat) (hd : 4 - 2 ≤ d) (hdHi : d ≤ 41)
    (hLive : lamStartExact d 4 2601 2900 ≤ 5601749) (hReg : Regular d 4 2) : HasBook d 4 2 := by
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

end R4H2

end Koala7000.Anchor25QCert.W11Regular7040

end BundlePiece0

section BundlePiece1

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.W11Regular7040

namespace R5H1

namespace p4
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 240966⟩
  | 2 => ⟨239, 75, 34, 3200000, 240785⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 250, 8, 518479, 1090565, 78079883481, 76256388880, 0⟩, ⟨1, 207, 6, 1090566, 1775131, 0, 0, 0⟩, ⟨2, 209, 3, 1775132, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_42)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_42)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (511313, 86581661, 29201515, 17474574479)
  | 1 => (259692, 34918561, 11778875, 5597532829)
  | 2 => (259692, 34918561, 11778875, 5597532829)
  | _ => (511313, 86581661, 29201515, 17474574479)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 4) (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_296_88_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_235_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_235_70_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 4 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 4 5 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p4

namespace p5
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 160710⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 259, 8, 649550, 1276885, 26367821240, 24550742167, 0⟩, ⟨1, 216, 6, 1276886, 2018917, 0, 0, 0⟩, ⟨2, 222, 3, 2018918, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_42)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_42)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (509292, 85983445, 29083394, 17297502543)
  | 1 => (258400, 34614941, 11718882, 5526182129)
  | 2 => (258400, 34614941, 11718882, 5526182129)
  | _ => (509292, 85983445, 29083394, 17297502543)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 5) (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_295_88_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_234_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_234_70_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 5 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 5 5 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p5

namespace p6
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 160742⟩
  | 2 => ⟨239, 75, 34, 3200000, 71593⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 259, 8, 780621, 1197830, 0, 0, 0⟩, ⟨1, 211, 6, 1197831, 1841273, 0, 0, 0⟩, ⟨2, 195, 2, 1841274, 5601749, 311644397386, 311445896195, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_42)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_42)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (507271, 85387250, 28965273, 17121625018)
  | 1 => (257108, 34312613, 11658889, 5455437377)
  | 2 => (257108, 34312613, 11658889, 5455437377)
  | _ => (507271, 85387250, 28965273, 17121625018)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 6) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_294_88_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_233_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_233_70_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 6 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 6 5 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p6

namespace p7
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 4483⟩
  | 1 => ⟨239, 75, 34, 3200000, 241194⟩
  | 2 => ⟨239, 75, 34, 3200000, 240845⟩
  | _ => ⟨239, 75, 34, 3200000, 4483⟩
private def bonds : List AQInterval := [⟨0, 208, 6, 911692, 1563368, 13246783515, 12762195390, 0⟩, ⟨1, 203, 5, 1563369, 2488732, 10031092275, 9669480855, 0⟩, ⟨2, 218, 3, 2488733, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (255816, 34011577, 11598896, 5385295989)
  | 1 => (255816, 34011577, 11598896, 5385295989)
  | 2 => (255816, 34011577, 11598896, 5385295989)
  | _ => (255816, 34011577, 11598896, 5385295989)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 7) (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_232_70_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_232_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_232_70_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 7 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 7 5 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p7

namespace p8
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨384, 128, 62, 4200000, 9809⟩
  | 2 => ⟨239, 75, 34, 3200000, 241166⟩
  | 3 => ⟨239, 75, 34, 3200000, 240884⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 253, 7, 1042763, 1131386, 0, 0, 0⟩, ⟨1, 344, 10, 1131387, 1692527, 0, 0, 0⟩, ⟨2, 208, 5, 1692528, 2661058, 0, 0, 0⟩, ⟨3, 219, 3, 2661059, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
  | 1 => (baseRank_128_62, tailRank_128_62)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_43.symm
  | 1, _ => rank_eq_128_62.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (1354941, 302019585, 112370853, 79431072063)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_284_88_43.symm
  | 1, _ => groupStats_384_128_62.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_83_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_83_42)
  | 1 => (baseRank_123_61, tailRank_123_61)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_83_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_83_42)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_83_42.symm
  | 1, _ => rank_eq_123_61.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (425313, 67246711, 22919645, 12661898809)
  | 1 => (1232343, 268303791, 98304255, 69036654939)
  | 2 => (254524, 33711833, 11538903, 5315755381)
  | 3 => (254524, 33711833, 11538903, 5315755381)
  | _ => (425313, 67246711, 22919645, 12661898809)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 8) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_276_83_42.symm
  | 1, _ => groupStats_376_123_61.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_231_70_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_231_70_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2601 2900 5601749 (384, 128, 62, 4200000) 8 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 8 5 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p8

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 240983⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 272, 7, 1173834, 1768991, 26012433054, 24422124049, 0⟩, ⟨1, 219, 5, 1768992, 2567813, 0, 0, 0⟩, ⟨2, 200, 2, 2567814, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_42)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_42)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (501208, 83610791, 28610910, 16601118489)
  | 1 => (253232, 33413381, 11478910, 5246812969)
  | 2 => (253232, 33413381, 11478910, 5246812969)
  | _ => (501208, 83610791, 28610910, 16601118489)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_291_88_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_230_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_230_70_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 9 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 9 5 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 107277⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 240923⟩
  | _ => ⟨384, 128, 62, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 350, 9, 1304905, 1590427, 171952291623, 168637611583, 0⟩, ⟨1, 214, 5, 1590428, 2243981, 24642211635, 24246773433, 0⟩, ⟨2, 185, 2, 2243982, 4452747, 166843998047, 166586944940, 0⟩, ⟨3, 272, 4, 4452748, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_123_61, tailRank_123_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (baseRank_123_61, tailRank_123_61)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => rank_eq_123_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1224531, 265370385, 97664973, 67935159033)
  | 1 => (251940, 33116221, 11418917, 5178466169)
  | 2 => (251940, 33116221, 11418917, 5178466169)
  | 3 => (251940, 33116221, 11418917, 5178466169)
  | _ => (1224531, 265370385, 97664973, 67935159033)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_374_123_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_229_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_229_70_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_229_70_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2601 2900 5601749 (384, 128, 62, 4200000) 10 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 5 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 1500⟩
  | 1 => ⟨284, 88, 43, 2000000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 241106⟩
  | 3 => ⟨239, 75, 34, 3200000, 240936⟩
  | _ => ⟨384, 128, 62, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 352, 9, 1435976, 1462392, 0, 0, 0⟩, ⟨1, 259, 6, 1462393, 2089832, 12477490659, 11313111808, 0⟩, ⟨2, 222, 5, 2089833, 3109445, 0, 0, 0⟩, ⟨3, 224, 3, 3109446, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_43.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_284_88_43.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_123_61, tailRank_123_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_83_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_83_42)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (baseRank_123_61, tailRank_123_61)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => rank_eq_123_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_83_42.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1220625, 263909541, 97345332, 67388803377)
  | 1 => (419895, 65756761, 22620752, 12252158947)
  | 2 => (250648, 32820353, 11358924, 5110712397)
  | 3 => (250648, 32820353, 11358924, 5110712397)
  | _ => (1220625, 263909541, 97345332, 67388803377)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_373_123_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_273_83_42.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_228_70_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_228_70_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2601 2900 5601749 (384, 128, 62, 4200000) 11 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 5 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨299, 85, 40, 3200000, 2384⟩
  | 1 => ⟨239, 75, 34, 3200000, 2384⟩
  | _ => ⟨299, 85, 40, 3200000, 2384⟩
private def bonds : List AQInterval := [⟨0, 274, 6, 1567047, 2469540, 2776611910, 1619460685, 0⟩, ⟨1, 181, 2, 2469541, 5601749, 119194957174, 118943815526, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_85_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_85_40)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_85_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_85_40)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_85_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (485645, 82625660, 26800265, 16817603450)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (485645, 82625660, 26800265, 16817603450)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.TailLow7040.groupStats_299_85_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_80_39, Koala7000.Anchor25QCert.UpperLow7040.tailRank_80_39)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_80_39, Koala7000.Anchor25QCert.UpperLow7040.tailRank_80_39)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_80_39.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (416640, 67885300, 21675720, 13254516940)
  | 1 => (249356, 32525777, 11298931, 5043549069)
  | _ => (416640, 67885300, 21675720, 13254516940)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_287_80_39.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_227_70_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 12 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 5 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 4644⟩
  | 1 => ⟨239, 75, 34, 3200000, 241730⟩
  | _ => ⟨384, 128, 62, 4200000, 4644⟩
private def bonds : List AQInterval := [⟨0, 355, 8, 1698118, 2479823, 222596929671, 219689567661, 0⟩, ⟨1, 161, 2, 2479824, 5601749, 154098914820, 153966580428, 0⟩]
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
  | 0 => (baseRank_123_61, tailRank_123_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (baseRank_123_61, tailRank_123_61)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => rank_eq_123_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1212813, 260999571, 96706050, 66304837599)
  | 1 => (248064, 32232493, 11238938, 4976973601)
  | _ => (1212813, 260999571, 96706050, 66304837599)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_371_123_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_226_70_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 13 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 5 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 31903⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 128, 62, 4200000, 31903⟩
private def bonds : List AQInterval := [⟨0, 359, 8, 1829189, 2416047, 51489062013, 48650413557, 0⟩, ⟨1, 230, 4, 2416048, 3374266, 31675983229, 31347795239, 0⟩, ⟨1, 207, 2, 3374267, 5601749, 200054009025, 199873972701, 0⟩]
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
  | 0 => (baseRank_123_61, tailRank_123_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (baseRank_123_61, tailRank_123_61)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => rank_eq_123_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1208907, 259550445, 96386409, 65767211853)
  | 1 => (246772, 31940501, 11178945, 4910983409)
  | _ => (1208907, 259550445, 96386409, 65767211853)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_370_123_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_225_70_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 14 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 5 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 31905⟩
  | 1 => ⟨239, 75, 34, 3200000, 2405⟩
  | _ => ⟨384, 128, 62, 4200000, 31905⟩
private def bonds : List AQInterval := [⟨0, 364, 8, 1960260, 2897668, 23009360472, 18703891899, 0⟩, ⟨1, 192, 2, 2897669, 5601749, 191769241320, 191603053944, 0⟩]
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
  | 0 => (baseRank_123_61, tailRank_123_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (baseRank_123_61, tailRank_123_61)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => rank_eq_123_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1205001, 258105225, 96066768, 65232480453)
  | 1 => (245480, 31649801, 11118952, 4845575909)
  | _ => (1205001, 258105225, 96066768, 65232480453)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_369_123_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_224_70_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 15 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 5 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 47641⟩
  | 1 => ⟨239, 75, 34, 3200000, 240937⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨360, 122, 59, 4100000, 47641⟩
private def bonds : List AQInterval := [⟨0, 342, 7, 2091331, 2737729, 139595503284, 137439489579, 0⟩, ⟨1, 233, 4, 2737730, 3813852, 0, 0, 0⟩, ⟨2, 242, 3, 3813853, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_117_58, tailRank_117_58)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (baseRank_117_58, tailRank_117_58)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => rank_eq_117_58.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1014210, 203065610, 76851040, 47893270060)
  | 1 => (244188, 31360393, 11058959, 4780748517)
  | 2 => (244188, 31360393, 11058959, 4780748517)
  | _ => (1014210, 203065610, 76851040, 47893270060)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_344_117_58.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_223_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_223_70_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 16 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 16 5 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 1500⟩
  | 1 => ⟨360, 122, 59, 4100000, 14466⟩
  | 2 => ⟨239, 75, 34, 3200000, 241127⟩
  | 3 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨384, 128, 62, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 364, 7, 2222402, 2302694, 207944110707, 205427605122, 0⟩, ⟨1, 340, 7, 2302695, 2971315, 0, 0, 0⟩, ⟨2, 229, 4, 2971316, 4297226, 0, 0, 0⟩, ⟨3, 251, 3, 4297227, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | 1 => (baseRank_122_59, tailRank_122_59)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | 1, _ => rank_eq_122_59.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | 1 => (1152000, 241264960, 90996920, 59536356160)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | 1, _ => groupStats_360_122_59.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_123_61, tailRank_123_61)
  | 1 => (baseRank_117_58, tailRank_117_58)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (baseRank_123_61, tailRank_123_61)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => rank_eq_123_61.symm
  | 1, _ => rank_eq_117_58.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1197189, 255226503, 95427486, 64171669443)
  | 1 => (1010670, 201847850, 76575510, 47474360620)
  | 2 => (242896, 31072277, 10998966, 4716498649)
  | 3 => (242896, 31072277, 10998966, 4716498649)
  | _ => (1197189, 255226503, 95427486, 64171669443)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_367_123_61.symm
  | 1, _ => groupStats_343_117_58.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_222_70_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_222_70_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2601 2900 5601749 (384, 128, 62, 4200000) 17 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 5 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨274, 91, 43, 3200000, 1715⟩
  | 1 => ⟨239, 75, 34, 3200000, 241213⟩
  | _ => ⟨274, 91, 43, 3200000, 1715⟩
private def bonds : List AQInterval := [⟨0, 271, 5, 2353473, 3271032, 9046145817, 8062841252, 0⟩, ⟨1, 195, 2, 3271033, 5601749, 163967644260, 163806073200, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_86_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_86_42)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_86_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_86_42)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_86_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (414090, 61594275, 23043184, 10808750685)
  | 1 => (241604, 30785453, 10938973, 4652823721)
  | _ => (414090, 61594275, 23043184, 10808750685)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_256_86_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_221_70_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 18 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 18 5 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨223, 83, 38, 3200000, 2306⟩
  | 1 => ⟨239, 75, 34, 3200000, 2306⟩
  | _ => ⟨223, 83, 38, 3200000, 2306⟩
private def bonds : List AQInterval := [⟨0, 220, 4, 2484544, 3974884, 2701704292, 2181449809, 0⟩, ⟨1, 233, 3, 3974885, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularHigh7040.baseRank_78_37, Koala7000.Anchor25QCert.RegularHigh7040.tailRank_78_37)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (Koala7000.Anchor25QCert.RegularHigh7040.baseRank_78_37, Koala7000.Anchor25QCert.RegularHigh7040.tailRank_78_37)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularHigh7040.rank_eq_78_37.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (264936, 31976525, 13290348, 4502994433)
  | 1 => (240312, 30499921, 10878980, 4589721149)
  | _ => (264936, 31976525, 13290348, 4502994433)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_204_78_37.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_220_70_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 19 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 19 5 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 9818⟩
  | 1 => ⟨239, 75, 34, 3200000, 107359⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 128, 62, 4200000, 9818⟩
private def bonds : List AQInterval := [⟨0, 372, 7, 2615615, 3239187, 0, 0, 0⟩, ⟨1, 233, 4, 3239188, 4453535, 0, 0, 0⟩, ⟨2, 246, 3, 4453536, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_123_61, tailRank_123_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (baseRank_123_61, tailRank_123_61)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => rank_eq_123_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1185471, 250937715, 94468563, 62601965223)
  | 1 => (239020, 30215681, 10818987, 4527188349)
  | 2 => (239020, 30215681, 10818987, 4527188349)
  | _ => (1185471, 250937715, 94468563, 62601965223)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_364_123_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_219_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_219_70_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 20 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 5 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 31923⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 128, 62, 4200000, 31923⟩
private def bonds : List AQInterval := [⟨0, 362, 6, 2746686, 3429808, 245782996551, 243693994461, 0⟩, ⟨1, 231, 3, 3429809, 4695208, 47858602610, 47615501248, 0⟩, ⟨1, 247, 3, 4695209, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_123_61, tailRank_123_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (baseRank_123_61, tailRank_123_61)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => rank_eq_123_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1181565, 249515931, 94148922, 62084435847)
  | 1 => (237728, 29932733, 10758994, 4465222737)
  | _ => (1181565, 249515931, 94148922, 62084435847)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_363_123_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_218_70_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 21 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 5 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 71191⟩
  | 1 => ⟨239, 75, 34, 3200000, 240925⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 128, 62, 4200000, 71191⟩
private def bonds : List AQInterval := [⟨0, 366, 6, 2877757, 3792948, 114415446834, 112358824461, 0⟩, ⟨1, 236, 3, 3792949, 5478672, 12345006975, 12108044424, 0⟩, ⟨2, 267, 3, 5478673, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_123_61, tailRank_123_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (baseRank_123_61, tailRank_123_61)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => rank_eq_123_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1177659, 248098053, 93829281, 61569746133)
  | 1 => (236436, 29651077, 10699001, 4403821729)
  | 2 => (236436, 29651077, 10699001, 4403821729)
  | _ => (1177659, 248098053, 93829281, 61569746133)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_362_123_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_217_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_217_70_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 22 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 5 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 106526⟩
  | 1 => ⟨239, 75, 34, 3200000, 240937⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 128, 62, 4200000, 106526⟩
private def bonds : List AQInterval := [⟨0, 371, 6, 3008828, 3829672, 153857521349, 151747353204, 0⟩, ⟨1, 236, 3, 3829673, 5453252, 12290606975, 12053651173, 0⟩, ⟨2, 268, 3, 5453253, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_123_61, tailRank_123_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (baseRank_123_61, tailRank_123_61)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => rank_eq_123_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1173753, 246684081, 93509640, 61057888269)
  | 1 => (235144, 29370713, 10639008, 4342982741)
  | 2 => (235144, 29370713, 10639008, 4342982741)
  | _ => (1173753, 246684081, 93509640, 61057888269)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_361_123_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_216_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_216_70_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 23 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 5 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | 1 => ⟨239, 75, 34, 3200000, 241350⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 207, 3, 3139899, 3959584, 13390466344, 13114570107, 0⟩, ⟨1, 196, 2, 3959585, 5601749, 93388464840, 93243820272, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_66_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_66_30)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_66_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_66_30)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_66_30.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (176638, 19230602, 7492266, 2459782792)
  | 1 => (233852, 29091641, 10579015, 4282703189)
  | _ => (176638, 19230602, 7492266, 2459782792)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_186_66_30.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_215_70_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 24 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 5 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | 1 => ⟨239, 75, 34, 3200000, 241338⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 211, 3, 3270970, 4173466, 1745309391, 1470857882, 0⟩, ⟨1, 199, 2, 4173467, 5601749, 83980461900, 83835817332, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_66_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_66_30)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_66_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_66_30)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_66_30.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (175491, 19017260, 7442170, 2420101180)
  | 1 => (232560, 28813861, 10519022, 4222980489)
  | _ => (175491, 19017260, 7442170, 2420101180)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_185_66_30.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_214_70_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 25 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 5 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p25

namespace p26
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | 1 => ⟨239, 75, 34, 3200000, 241328⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 215, 3, 3402041, 4312378, 0, 0, 0⟩, ⟨1, 201, 2, 4312379, 5601749, 71577261900, 71434156104, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_66_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_66_30)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_66_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_66_30)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_66_30.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (174344, 18805065, 7392074, 2380845105)
  | 1 => (231268, 28537373, 10459029, 4163812057)
  | _ => (174344, 18805065, 7392074, 2380845105)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 26) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_184_66_30.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_213_70_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 26 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 26 5 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p26

namespace p27
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 71241⟩
  | 1 => ⟨239, 75, 34, 3200000, 240945⟩
  | _ => ⟨384, 128, 62, 4200000, 71241⟩
private def bonds : List AQInterval := [⟨0, 360, 5, 3533112, 4388157, 273835800254, 272142616692, 0⟩, ⟨1, 245, 3, 4388158, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_123_61, tailRank_123_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (baseRank_123_61, tailRank_123_61)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => rank_eq_123_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1158129, 241067253, 92231076, 59038619073)
  | 1 => (229976, 28262177, 10399036, 4105195309)
  | _ => (1158129, 241067253, 92231076, 59038619073)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 27) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_357_123_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_212_70_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 27 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 27 5 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p27

namespace p28
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 231, 3, 3664183, 4614193, 23279415731, 23044572763, 0⟩, ⟨0, 211, 2, 4614194, 5601749, 83135638380, 82981761180, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (228684, 27988273, 10339043, 4047127661)
  | _ => (228684, 27988273, 10339043, 4047127661)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 28) (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_211_70_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 28 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 28 5 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p28

namespace p29
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 235, 3, 3795254, 4773094, 9042611349, 8807794980, 0⟩, ⟨0, 252, 3, 4773095, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (227392, 27715661, 10279050, 3989606529)
  | _ => (227392, 27715661, 10279050, 3989606529)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 29) (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_210_70_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 29 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 29 5 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p29

namespace p30
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 239, 3, 3926325, 4833733, 17564193911, 17321397445, 0⟩, ⟨0, 253, 3, 4833734, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (226100, 27444341, 10219057, 3932629329)
  | _ => (226100, 27444341, 10219057, 3932629329)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 30) (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_209_70_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 30 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 30 5 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p30

namespace p31
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 31998⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 245, 3, 4057396, 4688369, 7324180955, 7077511357, 0⟩, ⟨1, 251, 3, 4688370, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (224808, 27174313, 10159064, 3876193477)
  | 1 => (224808, 27174313, 10159064, 3876193477)
  | _ => (224808, 27174313, 10159064, 3876193477)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 31) (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_208_70_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_208_70_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 31 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 31 5 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 32005⟩
  | 1 => ⟨239, 75, 34, 3200000, 241398⟩
  | _ => ⟨239, 75, 34, 3200000, 32005⟩
private def bonds : List AQInterval := [⟨0, 240, 3, 4188467, 5240818, 0, 0, 0⟩, ⟨1, 208, 2, 5240819, 5601749, 575670720, 444875100, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (223516, 26905577, 10099071, 3820296389)
  | 1 => (223516, 26905577, 10099071, 3820296389)
  | _ => (223516, 26905577, 10099071, 3820296389)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 32) (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_207_70_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_207_70_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 32 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 32 5 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p32

namespace p33
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 200, 2, 4319538, 5601749, 54482757898, 54293175310, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_31)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_31.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (230256, 28116160, 10490000, 4050029200)
  | _ => (230256, 28116160, 10490000, 4050029200)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_210_71_31.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_66_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_66_30)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_66_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_66_30)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_66_30.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (166315, 17351816, 7041402, 2117774920)
  | _ => (166315, 17351816, 7041402, 2117774920)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 33) (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_177_66_30.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 33 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 33 5 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p33

namespace p34
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 203, 2, 4450609, 5601749, 65522888239, 65390990150, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_31)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_31.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (230256, 28116160, 10490000, 4050029200)
  | _ => (230256, 28116160, 10490000, 4050029200)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_210_71_31.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_66_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_66_30)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_66_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_66_30)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_66_30.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (165168, 17148797, 6991306, 2081840557)
  | _ => (165168, 17148797, 6991306, 2081840557)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 34) (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_176_66_30.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 34 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 34 5 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p34

namespace p35
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 106714⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 128, 62, 4200000, 106714⟩
private def bonds : List AQInterval := [⟨0, 352, 4, 4581680, 5597828, 186010651134, 184742968599, 0⟩, ⟨1, 236, 2, 5597829, 5601749, 47673200286, 47508599322, 0⟩]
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
  | 0 => (baseRank_123_61, tailRank_123_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (baseRank_123_61, tailRank_123_61)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => rank_eq_123_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1126881, 230021085, 89673948, 55133634633)
  | 1 => (219640, 26107121, 9919092, 3655811869)
  | _ => (1126881, 230021085, 89673948, 55133634633)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 35) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_349_123_61.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_204_70_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 35 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 35 5 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p35

namespace p36
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 71343⟩
  | _ => ⟨384, 128, 62, 4200000, 71343⟩
private def bonds : List AQInterval := [⟨0, 350, 4, 4712751, 5601749, 37305552438, 36092143773, 0⟩]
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
  | 0 => (baseRank_123_61, tailRank_123_61)
  | _ => (baseRank_123_61, tailRank_123_61)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => rank_eq_123_61.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1122975, 228657891, 89354307, 54657879927)
  | _ => (1122975, 228657891, 89354307, 54657879927)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 36) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_348_123_61.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 36 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 36 5 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p36

namespace p37
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 106749⟩
  | _ => ⟨384, 128, 62, 4200000, 106749⟩
private def bonds : List AQInterval := [⟨0, 354, 4, 4843822, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_123_61, tailRank_123_61)
  | _ => (baseRank_123_61, tailRank_123_61)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => rank_eq_123_61.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1119069, 227298603, 89034666, 54184847703)
  | _ => (1119069, 227298603, 89034666, 54184847703)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 37) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_347_123_61.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 37 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 37 5 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p37

namespace p38
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 159840⟩
  | _ => ⟨384, 128, 62, 4200000, 159840⟩
private def bonds : List AQInterval := [⟨0, 359, 4, 4974893, 5601749, 10845468018, 9601045713, 0⟩]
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
  | 0 => (baseRank_123_61, tailRank_123_61)
  | _ => (baseRank_123_61, tailRank_123_61)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => rank_eq_123_61.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1115163, 225943221, 88715025, 53714530149)
  | _ => (1115163, 225943221, 88715025, 53714530149)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 38) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_346_123_61.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 38 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 38 5 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p38

namespace p39
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 227, 2, 5105964, 5601749, 74857209025, 74692704929, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (214472, 25060601, 9679120, 3443885109)
  | _ => (214472, 25060601, 9679120, 3443885109)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 39) (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_200_70_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 39 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 39 5 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p39

namespace p40
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 231, 2, 5237035, 5601749, 67970803193, 67804838137, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (213180, 24802201, 9619127, 3392205109)
  | _ => (213180, 24802201, 9619127, 3392205109)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 40) (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_199_70_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 40 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 40 5 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p40

namespace p41
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 232, 2, 5368106, 5601749, 70252400286, 70084998090, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (211888, 24545093, 9559134, 3341040617)
  | _ => (211888, 24545093, 9559134, 3341040617)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 41) (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_198_70_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 41 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 41 5 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p41

theorem choose (d : Nat) (hd : 5 - 1 ≤ d) (hdHi : d ≤ 41)
    (hLive : lamStartExact d 5 2601 2900 ≤ 5601749) (hReg : Regular d 5 1) : HasBook d 5 1 := by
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

end R5H1

end Koala7000.Anchor25QCert.W11Regular7040

end BundlePiece1

section BundlePiece2

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.W11Regular7040

namespace R5H2

namespace p3
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 241011⟩
  | 2 => ⟨239, 75, 34, 3200000, 240752⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 245, 8, 387408, 946779, 114729156358, 112901114957, 0⟩, ⟨1, 200, 6, 946780, 1620206, 0, 0, 0⟩, ⟨2, 208, 3, 1620207, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_41)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_41)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (512064, 86965368, 29210426, 17609098248)
  | 1 => (259974, 35086623, 11770198, 5647514301)
  | 2 => (259974, 35086623, 11770198, 5647514301)
  | _ => (512064, 86965368, 29210426, 17609098248)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 3) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_297_88_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_236_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_236_70_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 3 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 3 5 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p3

namespace p4
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 240935⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 255, 8, 518479, 1165676, 56444440704, 54623630251, 0⟩, ⟨1, 211, 6, 1165677, 1909640, 0, 0, 0⟩, ⟨2, 221, 3, 1909641, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_41)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_41)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (510048, 86366616, 29092735, 17431268904)
  | 1 => (258687, 34782891, 11710545, 5575833549)
  | 2 => (258687, 34782891, 11710545, 5575833549)
  | _ => (510048, 86366616, 29092735, 17431268904)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 4) (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_296_88_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_235_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_235_70_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 4 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 4 5 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p4

namespace p5
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 14393⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 261, 8, 649550, 1293389, 559366008, 0, 0⟩, ⟨1, 217, 6, 1293390, 2065280, 0, 0, 0⟩, ⟨2, 223, 3, 2065281, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_41)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_41)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (508032, 85769880, 28975044, 17254635048)
  | 1 => (257400, 34480446, 11650892, 5504758974)
  | 2 => (257400, 34480446, 11650892, 5504758974)
  | _ => (508032, 85769880, 28975044, 17254635048)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 5) (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_295_88_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_234_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_234_70_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 5 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 5 5 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p5

namespace p6
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 160847⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 204, 6, 780621, 953049, 21569413950, 20857675923, 0⟩, ⟨0, 207, 6, 953050, 1486041, 0, 0, 0⟩, ⟨1, 213, 6, 1486042, 2312322, 0, 0, 0⟩, ⟨0, 225, 3, 2312323, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (256113, 34179288, 11591239, 5434288002)
  | 1 => (256113, 34179288, 11591239, 5434288002)
  | _ => (256113, 34179288, 11591239, 5434288002)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 6) (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_233_70_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_233_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 6 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 6 5 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p6

namespace p7
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 241194⟩
  | 2 => ⟨239, 75, 34, 3200000, 240845⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 252, 7, 911692, 1563368, 1228936115, 0, 0⟩, ⟨1, 203, 5, 1563369, 2488732, 0, 0, 0⟩, ⟨2, 218, 3, 2488733, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_83_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_83_41)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_83_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_83_41)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_83_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (427119, 67746973, 23019276, 12800471383)
  | 1 => (254826, 33879417, 11531586, 5364418059)
  | 2 => (254826, 33879417, 11531586, 5364418059)
  | _ => (427119, 67746973, 23019276, 12800471383)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 7) (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_277_83_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_232_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_232_70_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 7 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 7 5 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p7

namespace p8
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 240913⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 266, 7, 1042763, 1646872, 33969416282, 32378120114, 0⟩, ⟨1, 219, 5, 1646873, 2445461, 0, 0, 0⟩, ⟨2, 198, 2, 2445462, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_41)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_41)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (501984, 83991768, 28621971, 16731866088)
  | 1 => (253539, 33580833, 11471933, 5295146571)
  | 2 => (253539, 33580833, 11471933, 5295146571)
  | _ => (501984, 83991768, 28621971, 16731866088)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 8) (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_292_88_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_231_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_231_70_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 8 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 8 5 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p8

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 240983⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 273, 7, 1173834, 1767643, 1357448020, 0, 0⟩, ⟨1, 219, 5, 1767644, 2585184, 0, 0, 0⟩, ⟨2, 200, 2, 2585185, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_41)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_41)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (499968, 83403096, 28504280, 16559973864)
  | 1 => (252252, 33283536, 11412280, 5226470964)
  | 2 => (252252, 33283536, 11412280, 5226470964)
  | _ => (499968, 83403096, 28504280, 16559973864)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_291_88_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_230_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_230_70_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 9 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 9 5 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨259, 70, 34, 3200000, 2329⟩
  | 1 => ⟨239, 75, 34, 3200000, 2329⟩
  | _ => ⟨259, 70, 34, 3200000, 2329⟩
private def bonds : List AQInterval := [⟨0, 228, 5, 1304905, 2352770, 18476742893, 17896071066, 0⟩, ⟨1, 180, 1, 2352771, 5601749, 366902209638, 366781117095, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_32)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_32)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (244035, 34243066, 10324457, 5789770954)
  | 1 => (250965, 32987526, 11352627, 5158388664)
  | _ => (244035, 34243066, 10324457, 5789770954)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_249_65_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_229_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 10 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 5 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 4643⟩
  | 1 => ⟨239, 75, 34, 3200000, 2384⟩
  | _ => ⟨384, 128, 62, 4200000, 4643⟩
private def bonds : List AQInterval := [⟨0, 352, 9, 1435976, 2444823, 0, 0, 0⟩, ⟨1, 165, 1, 2444824, 5601749, 313900631685, 313794867312, 0⟩]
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
  | 0 => (baseRank_123_60, tailRank_123_60)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (baseRank_123_60, tailRank_123_60)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => rank_eq_123_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1220000, 263773760, 97268770, 67354218720)
  | 1 => (249678, 32692803, 11292974, 5090897097)
  | _ => (1220000, 263773760, 97268770, 67354218720)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_373_123_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_228_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 11 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 5 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 6687⟩
  | 1 => ⟨239, 75, 34, 3200000, 2395⟩
  | 2 => ⟨239, 75, 34, 3200000, 241056⟩
  | _ => ⟨360, 122, 59, 4100000, 6687⟩
private def bonds : List AQInterval := [⟨0, 337, 8, 1567047, 2409723, 139804884000, 136132593903, 0⟩, ⟨1, 205, 3, 2409724, 4517929, 93258246341, 92892145454, 0⟩, ⟨2, 267, 4, 4517930, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_117_57, tailRank_117_57)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (baseRank_117_57, tailRank_117_57)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => rank_eq_117_57.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1027789, 207853962, 77885474, 49565281966)
  | 1 => (248391, 32399367, 11233321, 5023993689)
  | 2 => (248391, 32399367, 11233321, 5023993689)
  | _ => (1027789, 207853962, 77885474, 49565281966)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_348_117_57.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_227_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_227_70_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 12 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 5 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 14459⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 128, 62, 4200000, 14459⟩
private def bonds : List AQInterval := [⟨0, 356, 8, 1698118, 2278223, 212588296742, 209668807970, 0⟩, ⟨1, 226, 4, 2278224, 3226216, 42027983229, 41698510944, 0⟩, ⟨1, 206, 2, 3226217, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_123_60, tailRank_123_60)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (baseRank_123_60, tailRank_123_60)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => rank_eq_123_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1212192, 260865280, 96629978, 66270807968)
  | 1 => (247104, 32107218, 11173668, 4957675866)
  | _ => (1212192, 260865280, 96629978, 66270807968)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_371_123_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_226_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 13 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 5 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 31903⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 128, 62, 4200000, 31903⟩
private def bonds : List AQInterval := [⟨0, 359, 8, 1829189, 2438969, 36104462013, 33267267768, 0⟩, ⟨1, 231, 4, 2438970, 3399387, 23387977480, 23058535367, 0⟩, ⟨1, 207, 2, 3399388, 5601749, 194438009025, 194258669436, 0⟩]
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
  | 0 => (baseRank_123_60, tailRank_123_60)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (baseRank_123_60, tailRank_123_60)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => rank_eq_123_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1208288, 259416896, 96310582, 65733457504)
  | 1 => (245817, 31816356, 11114015, 4891941054)
  | _ => (1208288, 259416896, 96310582, 65733457504)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_370_123_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_225_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 14 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 5 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 21440⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 241009⟩
  | _ => ⟨384, 128, 62, 4200000, 21440⟩
private def bonds : List AQInterval := [⟨0, 364, 8, 1960260, 2595793, 0, 0, 0⟩, ⟨1, 232, 4, 2595794, 3620654, 0, 0, 0⟩, ⟨2, 229, 3, 3620655, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_123_60, tailRank_123_60)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (baseRank_123_60, tailRank_123_60)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => rank_eq_123_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1204384, 257972416, 95991186, 65198999904)
  | 1 => (244530, 31526781, 11054362, 4826786679)
  | 2 => (244530, 31526781, 11054362, 4826786679)
  | _ => (1204384, 257972416, 95991186, 65198999904)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_369_123_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_224_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_224_70_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 15 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 5 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 1976⟩
  | 1 => ⟨239, 75, 34, 3200000, 240941⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 128, 62, 4200000, 1976⟩
private def bonds : List AQInterval := [⟨0, 361, 7, 2091331, 2700219, 352663395227, 350087364653, 0⟩, ⟨1, 232, 4, 2700220, 3747983, 0, 0, 0⟩, ⟨2, 242, 3, 3747984, 5601749, 39206734537, 38847339416, 0⟩]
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
  | 0 => (baseRank_123_60, tailRank_123_60)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (baseRank_123_60, tailRank_123_60)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => rank_eq_123_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1200480, 256531840, 95671790, 64667427360)
  | 1 => (243243, 31238493, 10994709, 4762210167)
  | 2 => (243243, 31238493, 10994709, 4762210167)
  | _ => (1200480, 256531840, 95671790, 64667427360)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_368_123_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_223_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_223_70_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 16 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 16 5 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 14460⟩
  | 1 => ⟨239, 75, 34, 3200000, 1715⟩
  | _ => ⟨360, 122, 59, 4100000, 14460⟩
private def bonds : List AQInterval := [⟨0, 342, 7, 2222402, 3064165, 0, 0, 0⟩, ⟨1, 189, 2, 3064166, 4930478, 95071340918, 94823192106, 0⟩, ⟨1, 242, 3, 4930479, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_117_57, tailRank_117_57)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (baseRank_117_57, tailRank_117_57)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => rank_eq_117_57.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1010099, 201733222, 76508989, 47447470546)
  | 1 => (241956, 30951492, 10935056, 4698208944)
  | _ => (1010099, 201733222, 76508989, 47447470546)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_343_117_57.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_222_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 17 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 5 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨274, 91, 43, 3200000, 1715⟩
  | 1 => ⟨239, 75, 34, 3200000, 241210⟩
  | _ => ⟨274, 91, 43, 3200000, 1715⟩
private def bonds : List AQInterval := [⟨0, 271, 5, 2353473, 3258087, 121540831, 0, 0⟩, ⟨1, 195, 2, 3258088, 5601749, 158927644260, 158766698475, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_86_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_86_41)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_86_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_86_41)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_86_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (413448, 61498297, 22988616, 10791951877)
  | 1 => (240669, 30665778, 10875403, 4634780436)
  | _ => (413448, 61498297, 22988616, 10791951877)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_256_86_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_221_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 18 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 18 5 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨223, 83, 38, 3200000, 2306⟩
  | 1 => ⟨239, 75, 34, 3200000, 2306⟩
  | _ => ⟨223, 83, 38, 3200000, 2306⟩
private def bonds : List AQInterval := [⟨0, 222, 4, 2484544, 4002339, 253451509, 0, 0⟩, ⟨1, 234, 3, 4002340, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.TailLow7040.baseRank_78_36, Koala7000.Anchor25QCert.TailLow7040.tailRank_78_36)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (Koala7000.Anchor25QCert.TailLow7040.baseRank_78_36, Koala7000.Anchor25QCert.TailLow7040.tailRank_78_36)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.TailLow7040.rank_eq_78_36.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (264106, 31875685, 13227278, 4488836263)
  | 1 => (239382, 30381351, 10815750, 4571922069)
  | _ => (264106, 31875685, 13227278, 4488836263)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_204_78_36.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_220_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 19 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 19 5 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 106581⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨360, 122, 59, 4100000, 106581⟩
private def bonds : List AQInterval := [⟨0, 349, 6, 2615615, 3260109, 201908063016, 200047629309, 0⟩, ⟨1, 227, 3, 3260110, 4498942, 54319406975, 54077236975, 0⟩, ⟨1, 246, 3, 4498943, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_117_57, tailRank_117_57)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (baseRank_117_57, tailRank_117_57)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => rank_eq_117_57.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (999485, 198103234, 75683098, 46206007574)
  | 1 => (238095, 30098211, 10756097, 4509631269)
  | _ => (999485, 198103234, 75683098, 46206007574)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_340_117_57.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_219_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 20 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 5 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 31926⟩
  | 1 => ⟨239, 75, 34, 3200000, 240954⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 128, 62, 4200000, 31926⟩
private def bonds : List AQInterval := [⟨0, 361, 6, 2746686, 3638403, 226269821679, 224192639867, 0⟩, ⟨1, 232, 3, 3638404, 5247855, 18985011349, 18748961501, 0⟩, ⟨2, 249, 3, 5247856, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_123_60, tailRank_123_60)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (baseRank_123_60, tailRank_123_60)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => rank_eq_123_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1180960, 249387520, 94074810, 62052567200)
  | 1 => (236808, 29816358, 10696444, 4447905462)
  | 2 => (236808, 29816358, 10696444, 4447905462)
  | _ => (1180960, 249387520, 94074810, 62052567200)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_363_123_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_218_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_218_70_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 21 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 5 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 71185⟩
  | 1 => ⟨239, 75, 34, 3200000, 240921⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 128, 62, 4200000, 71185⟩
private def bonds : List AQInterval := [⟨0, 367, 6, 2877757, 3781968, 111492221679, 109425889083, 0⟩, ⟨1, 236, 3, 3781969, 5460345, 4953006975, 4716961494, 0⟩, ⟨2, 268, 3, 5460346, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_123_60, tailRank_123_60)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (baseRank_123_60, tailRank_123_60)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => rank_eq_123_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1177056, 247970368, 93755414, 61538141024)
  | 1 => (235521, 29535792, 10636791, 4386742074)
  | 2 => (235521, 29535792, 10636791, 4386742074)
  | _ => (1177056, 247970368, 93755414, 61538141024)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_362_123_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_217_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_217_70_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 22 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 5 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | 1 => ⟨239, 75, 34, 3200000, 241373⟩
  | 2 => ⟨239, 75, 34, 3200000, 241499⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 204, 3, 3008828, 3790086, 13097933065, 12822073122, 0⟩, ⟨1, 193, 2, 3790087, 5413255, 98284467780, 98140382982, 0⟩, ⟨2, 205, 2, 5413256, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_66_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_66_29)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_66_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_66_29)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_66_29.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (176700, 19325755, 7474035, 2484592475)
  | 1 => (234234, 29256513, 10577138, 4326138531)
  | 2 => (234234, 29256513, 10577138, 4326138531)
  | _ => (176700, 19325755, 7474035, 2484592475)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_187_66_29.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_216_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_216_70_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 23 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 5 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | 1 => ⟨239, 75, 34, 3200000, 241344⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 209, 3, 3139899, 4020502, 7463917973, 7188756999, 0⟩, ⟨1, 197, 2, 4020503, 5601749, 91823661900, 91678044285, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_66_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_66_29)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_66_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_66_29)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_66_29.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (175560, 19112575, 7424380, 2444727815)
  | 1 => (232947, 28978521, 10517485, 4266092259)
  | _ => (175560, 19112575, 7424380, 2444727815)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_186_66_29.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_215_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 24 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 5 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | 1 => ⟨239, 75, 34, 3200000, 241336⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 213, 3, 3270970, 4167416, 3234670316, 2960034033, 0⟩, ⟨1, 199, 2, 4167417, 5601749, 79468461900, 79324377102, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_66_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_66_29)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_66_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_66_29)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_66_29.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (174420, 18900535, 7374725, 2405288375)
  | 1 => (231660, 28701816, 10457832, 4206600684)
  | _ => (174420, 18900535, 7374725, 2405288375)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_185_66_29.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_214_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 25 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 5 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p25

namespace p26
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | 1 => ⟨239, 75, 34, 3200000, 241329⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 216, 3, 3402041, 4227210, 0, 0, 0⟩, ⟨1, 200, 2, 4227211, 5601749, 82415658960, 82270041345, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_66_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_66_29)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_66_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_66_29)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_66_29.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (173280, 18689635, 7325070, 2366271875)
  | 1 => (230373, 28426398, 10398179, 4147661232)
  | _ => (173280, 18689635, 7325070, 2366271875)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 26) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_184_66_29.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_213_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 26 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 26 5 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p26

namespace p27
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 240922⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 229, 3, 3533112, 4442600, 34661811349, 34423816598, 0⟩, ⟨1, 247, 3, 4442601, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (229086, 28152267, 10338526, 4089271329)
  | 1 => (229086, 28152267, 10338526, 4089271329)
  | _ => (229086, 28152267, 10338526, 4089271329)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 27) (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_212_70_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_212_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 27 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 27 5 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p27

namespace p28
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 231, 3, 3664183, 4620341, 15951415731, 15717481893, 0⟩, ⟨0, 212, 2, 4620342, 5601749, 81282835440, 81128020923, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (227799, 27879423, 10278873, 4031428401)
  | _ => (227799, 27879423, 10278873, 4031428401)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 28) (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_211_70_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 28 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 28 5 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p28

namespace p29
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 236, 3, 3795254, 4763700, 3932206975, 3696288137, 0⟩, ⟨0, 252, 3, 4763701, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (226512, 27607866, 10219220, 3974129874)
  | _ => (226512, 27607866, 10219220, 3974129874)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 29) (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_210_70_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 29 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 29 5 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p29

namespace p30
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 241155⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 239, 3, 3926325, 4759237, 9980193911, 9738338335, 0⟩, ⟨1, 241, 3, 4759238, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (225225, 27337596, 10159567, 3917373174)
  | 1 => (225225, 27337596, 10159567, 3917373174)
  | _ => (225225, 27337596, 10159567, 3917373174)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 30) (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_209_70_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_209_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 30 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 30 5 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p30

namespace p31
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 4483⟩
  | 1 => ⟨239, 75, 34, 3200000, 160965⟩
  | _ => ⟨239, 75, 34, 3200000, 4483⟩
private def bonds : List AQInterval := [⟨0, 246, 3, 4057396, 5274072, 1586576665, 1338915758, 0⟩, ⟨1, 243, 3, 5274073, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (223938, 27068613, 10099914, 3861155727)
  | 1 => (223938, 27068613, 10099914, 3861155727)
  | _ => (223938, 27068613, 10099914, 3861155727)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 31) (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_208_70_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_208_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 31 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 31 5 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | 1 => ⟨239, 75, 34, 3200000, 241411⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 197, 2, 4188467, 5387516, 49903400489, 49714386028, 0⟩, ⟨1, 209, 2, 5387517, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_66_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_66_29)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_66_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_66_29)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_66_29.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (166440, 17448175, 7027140, 2140926935)
  | 1 => (222651, 26800917, 10040261, 3805474959)
  | _ => (166440, 17448175, 7027140, 2140926935)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 32) (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_178_66_29.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_207_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 32 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 32 5 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p32

namespace p33
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 201, 2, 4319538, 5601749, 54486856531, 54297273434, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_31)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_31.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (230256, 28116160, 10490000, 4050029200)
  | _ => (230256, 28116160, 10490000, 4050029200)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_210_71_31.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_66_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_66_29)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_66_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_66_29)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_66_29.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (165300, 17245255, 6977485, 2104807175)
  | _ => (165300, 17245255, 6977485, 2104807175)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 33) (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_177_66_29.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 33 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 33 5 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p33

namespace p34
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 204, 2, 4450609, 5601749, 61119685711, 60987330278, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_31)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_31.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (230256, 28116160, 10490000, 4050029200)
  | _ => (230256, 28116160, 10490000, 4050029200)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_210_71_31.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_66_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_66_29)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_66_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_66_29)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_66_29.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (164160, 17043475, 6927830, 2069092115)
  | _ => (164160, 17043475, 6927830, 2069092115)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 34) (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_176_66_29.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 34 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 34 5 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p34

namespace p35
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 106705⟩
  | _ => ⟨384, 128, 62, 4200000, 106705⟩
private def bonds : List AQInterval := [⟨0, 353, 4, 4581680, 5601749, 190210634250, 188935851767, 0⟩]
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
  | 0 => (baseRank_123_60, tailRank_123_60)
  | _ => (baseRank_123_60, tailRank_123_60)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => rank_eq_123_60.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1126304, 229902656, 89603266, 55105325024)
  | _ => (1126304, 229902656, 89603266, 55105325024)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 35) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_349_123_60.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 35 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 35 5 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p35

namespace p36
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 106750⟩
  | _ => ⟨384, 128, 62, 4200000, 106750⟩
private def bonds : List AQInterval := [⟨0, 351, 4, 4712751, 5601749, 41803735554, 40583198754, 0⟩]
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
  | 0 => (baseRank_123_60, tailRank_123_60)
  | _ => (baseRank_123_60, tailRank_123_60)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => rank_eq_123_60.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1122400, 228540160, 89283870, 54629813920)
  | _ => (1122400, 228540160, 89283870, 54629813920)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 36) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_348_123_60.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 36 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 36 5 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p36

namespace p37
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 159855⟩
  | _ => ⟨384, 128, 62, 4200000, 159855⟩
private def bonds : List AQInterval := [⟨0, 355, 4, 4843822, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_123_60, tailRank_123_60)
  | _ => (baseRank_123_60, tailRank_123_60)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => rank_eq_123_60.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1118496, 227181568, 88964474, 54157023904)
  | _ => (1118496, 227181568, 88964474, 54157023904)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 37) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_347_123_60.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 37 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 37 5 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p37

namespace p38
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 223, 2, 4974893, 5601749, 76553214877, 76390823615, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (214929, 25221768, 9682343, 3482516466)
  | _ => (214929, 25221768, 9682343, 3482516466)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 38) (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_201_70_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 38 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 38 5 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p38

namespace p39
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 228, 2, 5105964, 5601749, 72444406106, 72279042505, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (213642, 24963081, 9622690, 3430520379)
  | _ => (213642, 24963081, 9622690, 3430520379)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 39) (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_200_70_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 39 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 39 5 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p39

namespace p40
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 232, 2, 5237035, 5601749, 65455600286, 65288793193, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (212355, 24705681, 9563037, 3379040379)
  | _ => (212355, 24705681, 9563037, 3379040379)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 40) (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_199_70_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 40 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 40 5 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p40

namespace p41
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 233, 2, 5368106, 5601749, 67605997386, 67437772209, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (211068, 24449568, 9503384, 3328073892)
  | _ => (211068, 24449568, 9503384, 3328073892)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 41) (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_198_70_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 41 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 41 5 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p41

theorem choose (d : Nat) (hd : 5 - 2 ≤ d) (hdHi : d ≤ 41)
    (hLive : lamStartExact d 5 2601 2900 ≤ 5601749) (hReg : Regular d 5 2) : HasBook d 5 2 := by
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

end R5H2

end Koala7000.Anchor25QCert.W11Regular7040

end BundlePiece2

section BundlePiece3

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.W11Regular7040

namespace R6H1

namespace p5
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 240931⟩
  | 2 => ⟨239, 75, 34, 3200000, 240785⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 259, 7, 646649, 1356468, 0, 0, 0⟩, ⟨1, 210, 5, 1356469, 2253067, 0, 0, 0⟩, ⟨2, 217, 3, 2253068, 5601749, 0, 0, 0⟩]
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
  | 0 => (499445, 84204449, 28216858, 16932313949)
  | 1 => (252229, 33729496, 11286912, 5381897604)
  | 2 => (252229, 33729496, 11286912, 5381897604)
  | _ => (499445, 84204449, 28216858, 16932313949)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 5) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_295_87_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_234_69_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_234_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 5 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 5 6 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p5

namespace p6
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 71624⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 200, 5, 777720, 1025518, 54530168275, 54113808173, 0⟩, ⟨1, 198, 5, 1025519, 1729667, 24645418924, 24252874058, 0⟩, ⟨0, 195, 3, 1729668, 3256358, 61497809386, 61135648778, 0⟩, ⟨0, 248, 3, 3256359, 5601749, 0, 0, 0⟩]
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
  | 0 => (250971, 33435124, 11229299, 5313014556)
  | 1 => (250971, 33435124, 11229299, 5313014556)
  | _ => (250971, 33435124, 11229299, 5313014556)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 6) (b.w - 6) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_233_69_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_233_69_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 6 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 6 6 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p6

namespace p7
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 9701⟩
  | 2 => ⟨239, 75, 34, 3200000, 241117⟩
  | 3 => ⟨239, 75, 34, 3200000, 240871⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 205, 5, 908791, 1004894, 30376568275, 29963204729, 0⟩, ⟨1, 200, 5, 1004895, 1679917, 26171804361, 25773288615, 0⟩, ⟨2, 210, 5, 1679918, 2683752, 0, 0, 0⟩, ⟨3, 220, 3, 2683753, 5601749, 0, 0, 0⟩]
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
  | 0 => (249713, 33142010, 11171686, 5244718994)
  | 1 => (249713, 33142010, 11171686, 5244718994)
  | 2 => (249713, 33142010, 11171686, 5244718994)
  | 3 => (249713, 33142010, 11171686, 5244718994)
  | _ => (249713, 33142010, 11171686, 5244718994)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 7) (b.w - 6) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_232_69_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_232_69_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_232_69_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_232_69_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2601 2900 5601749 (384, 128, 62, 4200000) 7 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 7 6 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p7

namespace p8
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 31986⟩
  | 1 => ⟨239, 75, 34, 3200000, 32021⟩
  | 2 => ⟨239, 75, 34, 3200000, 240890⟩
  | _ => ⟨239, 75, 34, 3200000, 31986⟩
private def bonds : List AQInterval := [⟨0, 206, 5, 1039862, 1830428, 7534511625, 6942691815, 0⟩, ⟨1, 215, 5, 1830429, 2857462, 0, 0, 0⟩, ⟨2, 222, 3, 2857463, 5601749, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 8 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 8 6 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p8

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 241004⟩
  | 2 => ⟨239, 75, 34, 3200000, 240690⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 269, 6, 1170933, 1986856, 24521427319, 23158029268, 0⟩, ⟨1, 213, 4, 1986857, 3053389, 0, 0, 0⟩, ⟨2, 235, 3, 3053390, 5601749, 0, 0, 0⟩]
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
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_291_87_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_230_69_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_230_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 9 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 9 6 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 47565⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 128, 62, 4200000, 47565⟩
private def bonds : List AQInterval := [⟨0, 344, 8, 1302004, 2034730, 99176360472, 94863692304, 0⟩, ⟨1, 221, 4, 2034731, 3021288, 11237588996, 10914226144, 0⟩, ⟨1, 205, 2, 3021289, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_122_61, tailRank_122_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | _ => (baseRank_122_61, tailRank_122_61)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => rank_eq_122_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1207016, 261294939, 95510628, 66867589899)
  | 1 => (245939, 32270216, 10998847, 5043332064)
  | _ => (1207016, 261294939, 95510628, 66867589899)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_374_122_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_229_69_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 10 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 6 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 1500⟩
  | 1 => ⟨360, 122, 59, 4100000, 3240⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨384, 128, 62, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 348, 8, 1433075, 1602445, 0, 0, 0⟩, ⟨1, 325, 7, 1602446, 2458096, 194121299186, 191918678872, 0⟩, ⟨2, 195, 2, 2458097, 4729728, 222835085805, 222571086303, 0⟩, ⟨2, 249, 3, 4729729, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_122_61, tailRank_122_61)
  | 1 => (baseRank_116_58, tailRank_116_58)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | _ => (baseRank_122_61, tailRank_122_61)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => rank_eq_122_61.symm
  | 1, _ => rank_eq_116_58.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1203172, 259857283, 95198613, 66329906555)
  | 1 => (1016452, 205838492, 76420104, 49199618560)
  | 2 => (244681, 31982134, 10941234, 4977361286)
  | _ => (1203172, 259857283, 95198613, 66329906555)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_373_122_61.symm
  | 1, _ => groupStats_349_116_58.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_228_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 11 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 6 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 240927⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 284, 6, 1564146, 2224187, 1497451264, 0, 0⟩, ⟨1, 222, 4, 2224188, 3220196, 0, 0, 0⟩, ⟨2, 210, 2, 3220197, 5601749, 193865194494, 193680157161, 0⟩]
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
  | 0 => (568841, 96260794, 34662406, 19290370176)
  | 1 => (243423, 31695310, 10883621, 4911965414)
  | 2 => (243423, 31695310, 10883621, 4911965414)
  | _ => (568841, 96260794, 34662406, 19290370176)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_293_94_46.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_227_69_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_227_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 12 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 6 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 21431⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 241025⟩
  | _ => ⟨360, 122, 59, 4100000, 21431⟩
private def bonds : List AQInterval := [⟨0, 332, 7, 1695217, 2557427, 48863936000, 45657795760, 0⟩, ⟨1, 215, 3, 2557428, 3965510, 82911406975, 82665689780, 0⟩, ⟨2, 234, 3, 3965511, 5601749, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 13 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 6 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 262, 5, 1826288, 2077708, 0, 0, 0⟩, ⟨1, 222, 4, 2077709, 2912364, 12120783229, 11795021306, 0⟩, ⟨2, 201, 2, 2912365, 5284693, 181277715518, 181018871727, 0⟩, ⟨2, 254, 3, 5284694, 5601749, 0, 0, 0⟩]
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
  | 0 => (405720, 62830299, 21595028, 11577934179)
  | 1 => (240907, 31125436, 10768395, 4782888324)
  | 2 => (240907, 31125436, 10768395, 4782888324)
  | _ => (405720, 62830299, 21595028, 11577934179)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_270_82_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_225_69_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_225_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 14 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 6 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 31903⟩
  | 1 => ⟨239, 75, 34, 3200000, 241151⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 128, 62, 4200000, 31903⟩
private def bonds : List AQInterval := [⟨0, 354, 7, 1957359, 2754694, 74670715413, 70898275317, 0⟩, ⟨1, 223, 4, 2754695, 4016053, 0, 0, 0⟩, ⟨2, 245, 3, 4016054, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_122_61, tailRank_122_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | _ => (baseRank_122_61, tailRank_122_61)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => rank_eq_122_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1187796, 254145099, 93950553, 64207810979)
  | 1 => (239649, 30842386, 10710782, 4719202074)
  | 2 => (239649, 30842386, 10710782, 4719202074)
  | _ => (1187796, 254145099, 93950553, 64207810979)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_369_122_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_224_69_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_224_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 15 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 6 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 32046⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 283, 5, 2088430, 2922762, 2694271175, 1560307032, 0⟩, ⟨1, 220, 4, 2922763, 4217356, 0, 0, 0⟩, ⟨2, 246, 3, 4217357, 5601749, 0, 0, 0⟩]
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
  | 0 => (477687, 77894629, 26959151, 15102248569)
  | 1 => (238391, 30560594, 10653169, 4656080666)
  | 2 => (238391, 30560594, 10653169, 4656080666)
  | _ => (477687, 77894629, 26959151, 15102248569)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_284_87_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_223_69_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_223_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 16 6 1 bonds = true :=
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
private def bonds : List AQInterval := [⟨0, 341, 6, 2219501, 2859569, 144185595492, 141427569437, 0⟩, ⟨1, 218, 3, 2859570, 4068725, 54709305795, 54347987386, 0⟩, ⟨1, 215, 2, 4068726, 5601749, 119596409025, 119426354472, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 17 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 6 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 21432⟩
  | 1 => ⟨239, 75, 34, 3200000, 240989⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 128, 62, 4200000, 21432⟩
private def bonds : List AQInterval := [⟨0, 360, 6, 2350572, 3204576, 245795347196, 243607349980, 0⟩, ⟨1, 223, 3, 3204577, 4580154, 32489011349, 32251286161, 0⟩, ⟨2, 250, 3, 4580155, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_122_61, tailRank_122_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | _ => (baseRank_122_61, tailRank_122_61)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => rank_eq_122_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1176264, 249901323, 93014508, 62646093723)
  | 1 => (235875, 30000784, 10537943, 4531522312)
  | 2 => (235875, 30000784, 10537943, 4531522312)
  | _ => (1176264, 249901323, 93014508, 62646093723)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_366_122_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_221_69_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_221_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 18 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 18 6 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 71135⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 128, 62, 4200000, 71135⟩
private def bonds : List AQInterval := [⟨0, 362, 6, 2481643, 3166739, 255686297849, 253477774939, 0⟩, ⟨1, 224, 3, 3166740, 4471529, 10702649764, 10346790931, 0⟩, ⟨1, 251, 3, 4471530, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_122_61, tailRank_122_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | _ => (baseRank_122_61, tailRank_122_61)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => rank_eq_122_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1172420, 248494419, 92702493, 62131166859)
  | 1 => (234617, 29722766, 10480330, 4470080334)
  | _ => (1172420, 248494419, 92702493, 62131166859)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_365_122_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_220_69_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 19 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 19 6 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 1500⟩
  | 1 => ⟨284, 88, 43, 2000000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨384, 128, 62, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 363, 6, 2612714, 2704399, 110925021579, 108779302878, 0⟩, ⟨1, 268, 4, 2704400, 3659613, 11602401116, 10825496660, 0⟩, ⟨2, 209, 2, 3659614, 5601749, 138322814877, 138152760324, 0⟩]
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
  | 0 => (baseRank_122_61, tailRank_122_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_82_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_82_42)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | _ => (baseRank_122_61, tailRank_122_61)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => rank_eq_122_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_82_42.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1168576, 247091359, 92390478, 61619049959)
  | 1 => (395136, 59999079, 21018158, 10820551959)
  | 2 => (233359, 29446006, 10422717, 4409193134)
  | _ => (1168576, 247091359, 92390478, 61619049959)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_364_122_61.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_264_82_42.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_219_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 20 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 6 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 241150⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 271, 4, 2743785, 3670215, 16278455483, 15500622830, 0⟩, ⟨1, 223, 3, 3670216, 5484008, 0, 0, 0⟩, ⟨2, 262, 3, 5484009, 5601749, 0, 0, 0⟩]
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
  | 0 => (393372, 59533383, 20922013, 10697608215)
  | 1 => (232101, 29170504, 10365104, 4348858196)
  | 2 => (232101, 29170504, 10365104, 4348858196)
  | _ => (393372, 59533383, 20922013, 10697608215)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 6) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_263_82_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_218_69_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_218_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 21 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 6 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 31925⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨360, 122, 59, 4100000, 31925⟩
private def bonds : List AQInterval := [⟨0, 339, 5, 2874856, 3829990, 197718739039, 196206492197, 0⟩, ⟨1, 209, 2, 3829991, 5601749, 120866820744, 120701261025, 0⟩]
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
  | 0 => (978161, 192666388, 73465207, 44668031874)
  | 1 => (230843, 28896260, 10307491, 4289073004)
  | _ => (978161, 192666388, 73465207, 44668031874)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_338_116_58.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_217_69_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 22 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 6 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | 1 => ⟨239, 75, 34, 3200000, 161055⟩
  | 2 => ⟨239, 75, 34, 3200000, 241297⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 205, 3, 3005927, 3571594, 6508592807, 6233550353, 0⟩, ⟨1, 188, 2, 3571595, 4801249, 99638070720, 99494985171, 0⟩, ⟨2, 208, 2, 4801250, 5601749, 31113253080, 30971665809, 0⟩]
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
  | 0, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_187_65_30.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_216_69_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_216_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 23 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 6 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 47615⟩
  | 1 => ⟨239, 75, 34, 3200000, 240926⟩
  | _ => ⟨384, 128, 62, 4200000, 47615⟩
private def bonds : List AQInterval := [⟨0, 361, 5, 3136998, 4036777, 320766369871, 318977288180, 0⟩, ⟨1, 240, 3, 4036778, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_122_61, tailRank_122_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | _ => (baseRank_122_61, tailRank_122_61)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => rank_eq_122_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1153200, 241517559, 91142418, 59598528239)
  | 1 => (228327, 28351546, 10192265, 4171141794)
  | _ => (1153200, 241517559, 91142418, 59598528239)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_360_122_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_215_69_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 24 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 6 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 47638⟩
  | 1 => ⟨239, 75, 34, 3200000, 71599⟩
  | _ => ⟨384, 128, 62, 4200000, 47638⟩
private def bonds : List AQInterval := [⟨0, 359, 5, 3268069, 4212145, 167995716175, 166279157650, 0⟩, ⟨1, 244, 3, 4212146, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_122_61, tailRank_122_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | _ => (baseRank_122_61, tailRank_122_61)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => rank_eq_122_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1149356, 240133719, 90830403, 59100345839)
  | 1 => (227069, 28081076, 10134652, 4112990744)
  | _ => (1149356, 240133719, 90830403, 59100345839)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_359_122_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_214_69_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 25 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 6 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p25

namespace p26
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 4485⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 231, 3, 3399140, 4288845, 25071389579, 24825941947, 0⟩, ⟨1, 245, 3, 4288846, 5601749, 0, 0, 0⟩]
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
  | 0 => (225811, 27811864, 10077039, 4055379376)
  | 1 => (225811, 27811864, 10077039, 4055379376)
  | _ => (225811, 27811864, 10077039, 4055379376)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 26) (b.w - 6) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_213_69_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_213_69_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 26 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 26 6 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p26

namespace p27
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 14393⟩
  | 1 => ⟨239, 75, 34, 3200000, 71652⟩
  | _ => ⟨239, 75, 34, 3200000, 14393⟩
private def bonds : List AQInterval := [⟨0, 233, 3, 3530211, 4727512, 7148193911, 6906689680, 0⟩, ⟨1, 244, 3, 4727513, 5601749, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 27 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 27 6 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p27

namespace p28
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 6569⟩
  | 1 => ⟨239, 75, 34, 3200000, 9713⟩
  | _ => ⟨239, 75, 34, 3200000, 6569⟩
private def bonds : List AQInterval := [⟨0, 237, 3, 3661282, 4762980, 0, 0, 0⟩, ⟨1, 237, 3, 4762981, 5601749, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 28 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 28 6 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p28

namespace p29
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 6720⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 128, 62, 4200000, 6720⟩
private def bonds : List AQInterval := [⟨0, 367, 5, 3792353, 4535428, 0, 0, 0⟩, ⟨1, 223, 2, 4535429, 5601749, 88678003193, 88509469150, 0⟩]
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
  | 0 => (baseRank_122_61, tailRank_122_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | _ => (baseRank_122_61, tailRank_122_61)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => rank_eq_122_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1133980, 234636799, 89582343, 57135177719)
  | 1 => (222037, 27011776, 9904200, 3885758204)
  | _ => (1133980, 234636799, 89582343, 57135177719)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 29) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_355_122_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_210_69_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 29 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 29 6 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p29

namespace p30
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 71216⟩
  | 1 => ⟨384, 128, 62, 4200000, 159783⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 128, 62, 4200000, 71216⟩
private def bonds : List AQInterval := [⟨0, 375, 5, 3923424, 4117582, 0, 0, 0⟩, ⟨1, 344, 4, 4117583, 5455255, 294908183598, 293603395855, 0⟩, ⟨2, 238, 2, 5455256, 5601749, 42322788735, 42154265808, 0⟩]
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
  | 0 => (baseRank_122_61, tailRank_122_61)
  | 1 => (baseRank_122_61, tailRank_122_61)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | _ => (baseRank_122_61, tailRank_122_61)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => rank_eq_122_61.symm
  | 1, _ => rank_eq_122_61.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1130136, 233272179, 89270328, 56650737619)
  | 1 => (1130136, 233272179, 89270328, 56650737619)
  | 2 => (220779, 26747596, 9846587, 3830280404)
  | _ => (1130136, 233272179, 89270328, 56650737619)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 30) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_354_122_61.symm
  | 1, _ => groupStats_354_122_61.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_209_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 30 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 30 6 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p30

namespace p31
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 4650⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨384, 128, 62, 4200000, 4650⟩
private def bonds : List AQInterval := [⟨0, 352, 4, 4054495, 5220259, 372599648621, 371233931303, 0⟩, ⟨1, 217, 2, 5220260, 5601749, 2889244260, 2747656989, 0⟩]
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
  | 0 => (baseRank_122_61, tailRank_122_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | _ => (baseRank_122_61, tailRank_122_61)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => rank_eq_122_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1126292, 231911403, 88958313, 56169022915)
  | 1 => (219521, 26484674, 9788974, 3775329706)
  | _ => (1126292, 231911403, 88958313, 56169022915)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 31) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_353_122_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_208_69_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 31 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 31 6 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | 1 => ⟨239, 75, 34, 3200000, 241337⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 198, 2, 4185566, 5333609, 38763655137, 38576022700, 0⟩, ⟨1, 212, 2, 5333610, 5601749, 0, 0, 0⟩]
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
  | 0 => (163494, 17102886, 6829610, 2096802924)
  | 1 => (218263, 26223010, 9731361, 3720903594)
  | _ => (163494, 17102886, 6829610, 2096802924)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 32) (b.w - 6) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_178_65_30.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_207_69_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 32 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 32 6 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p32

namespace p33
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 202, 2, 4316637, 5601749, 36080787404, 35893487810, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_31)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_31.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (230256, 28116160, 10490000, 4050029200)
  | _ => (230256, 28116160, 10490000, 4050029200)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_210_71_31.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_30.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (162378, 16904238, 6781560, 2061443580)
  | _ => (162378, 16904238, 6781560, 2061443580)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 33) (b.w - 6) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_177_65_30.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 33 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 33 6 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p33

namespace p34
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 71276⟩
  | _ => ⟨384, 128, 62, 4200000, 71276⟩
private def bonds : List AQInterval := [⟨0, 355, 4, 4447708, 5601749, 162641732950, 161329340275, 0⟩]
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
  | 0 => (baseRank_122_61, tailRank_122_61)
  | _ => (baseRank_122_61, tailRank_122_61)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => rank_eq_122_61.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1114760, 227852139, 88022268, 54740154299)
  | _ => (1114760, 227852139, 88022268, 54740154299)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 34) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_350_122_61.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 34 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 34 6 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p34

namespace p35
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 106649⟩
  | _ => ⟨384, 128, 62, 4200000, 106649⟩
private def bonds : List AQInterval := [⟨0, 359, 4, 4578779, 5601749, 81917732950, 80612970615, 0⟩]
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
  | 0 => (baseRank_122_61, tailRank_122_61)
  | _ => (baseRank_122_61, tailRank_122_61)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => rank_eq_122_61.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1110916, 226506739, 87710253, 54269264299)
  | _ => (1110916, 226506739, 87710253, 54269264299)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 35) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_349_122_61.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 35 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 35 6 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p35

namespace p36
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 159704⟩
  | _ => ⟨384, 128, 62, 4200000, 159704⟩
private def bonds : List AQInterval := [⟨0, 363, 4, 4709850, 5601749, 1193732950, 0, 0⟩]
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
  | 0 => (baseRank_122_61, tailRank_122_61)
  | _ => (baseRank_122_61, tailRank_122_61)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => rank_eq_122_61.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1107072, 225165183, 87398238, 53801061255)
  | _ => (1107072, 225165183, 87398238, 53801061255)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 36) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_348_122_61.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 36 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 36 6 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p36

namespace p37
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 159703⟩
  | _ => ⟨384, 128, 62, 4200000, 159703⟩
private def bonds : List AQInterval := [⟨0, 366, 4, 4840921, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_122_61, tailRank_122_61)
  | _ => (baseRank_122_61, tailRank_122_61)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => rank_eq_122_61.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1103228, 223827471, 87086223, 53335537479)
  | _ => (1103228, 223827471, 87086223, 53335537479)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 37) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_347_122_61.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 37 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 37 6 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p37

namespace p38
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 226, 2, 4971992, 5601749, 60783606106, 60619689173, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 38 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 38 6 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p38

namespace p39
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 229, 2, 5103063, 5601749, 51170803193, 51006922387, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 39 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 39 6 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p39

namespace p40
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 232, 2, 5234134, 5601749, 41532400286, 41368561165, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 40 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 40 6 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p40

namespace p41
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 237, 2, 5365205, 5601749, 52649185870, 52478244419, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 41 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 41 6 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p41

theorem choose (d : Nat) (hd : 6 - 1 ≤ d) (hdHi : d ≤ 41)
    (hLive : lamStartExact d 6 2601 2900 ≤ 5601749) (hReg : Regular d 6 1) : HasBook d 6 1 := by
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

end Koala7000.Anchor25QCert.W11Regular7040

end BundlePiece3

section BundlePiece4

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.W11Regular7040

namespace R6H2

namespace p4
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 255, 7, 515578, 1328609, 2518778113, 931383790, 0⟩, ⟨1, 197, 4, 1328610, 2334775, 0, 0, 0⟩, ⟨1, 228, 3, 2334776, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_87_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_87_41)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_87_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_87_41)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_87_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (500409, 84617813, 28244503, 17070970063)
  | 1 => (252681, 33916520, 11290125, 5434008778)
  | _ => (500409, 84617813, 28244503, 17070970063)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 4) (b.w - 6) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_296_87_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_235_69_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 4 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 4 6 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p4

namespace p5
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 240963⟩
  | 2 => ⟨239, 75, 34, 3200000, 241188⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 251, 7, 646649, 1053381, 0, 0, 0⟩, ⟨1, 200, 5, 1053382, 1820865, 16101404361, 15704137974, 0⟩, ⟨2, 180, 2, 1820866, 5601749, 230620441320, 230449433967, 0⟩]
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
  | 0 => (498435, 84033509, 28130508, 16898016079)
  | 1 => (251427, 33621830, 11232782, 5364756628)
  | 2 => (251427, 33621830, 11232782, 5364756628)
  | _ => (498435, 84033509, 28130508, 16898016079)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 5) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_295_87_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_234_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_234_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 5 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 5 6 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p5

namespace p6
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 21439⟩
  | 2 => ⟨239, 75, 34, 3200000, 241002⟩
  | 3 => ⟨239, 75, 34, 3200000, 240649⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 200, 5, 777720, 930551, 40520111625, 39924199539, 0⟩, ⟨1, 197, 5, 930552, 1624354, 13893426226, 13505114174, 0⟩, ⟨2, 205, 4, 1624355, 2695229, 31890435621, 31583020656, 0⟩, ⟨3, 231, 3, 2695230, 5601749, 0, 0, 0⟩]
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
  | 0 => (250173, 33328394, 11175439, 5296092604)
  | 1 => (250173, 33328394, 11175439, 5296092604)
  | 2 => (250173, 33328394, 11175439, 5296092604)
  | 3 => (250173, 33328394, 11175439, 5296092604)
  | _ => (250173, 33328394, 11175439, 5296092604)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 6) (b.w - 6) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_233_69_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_233_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_233_69_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_233_69_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2601 2900 5601749 (384, 128, 62, 4200000) 6 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 6 6 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p6

namespace p7
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 47824⟩
  | 1 => ⟨239, 75, 34, 3200000, 160849⟩
  | 2 => ⟨239, 75, 34, 3200000, 240852⟩
  | _ => ⟨239, 75, 34, 3200000, 47824⟩
private def bonds : List AQInterval := [⟨0, 202, 5, 908791, 1679276, 16443311625, 15850386567, 0⟩, ⟨1, 210, 5, 1679277, 2687770, 0, 0, 0⟩, ⟨2, 221, 3, 2687771, 5601749, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 7 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 7 6 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p7

namespace p8
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 240989⟩
  | 2 => ⟨239, 75, 34, 3200000, 240669⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 265, 6, 1039862, 1864906, 47037132439, 45670941034, 0⟩, ⟨1, 211, 4, 1864907, 2931822, 14453623902, 14143719747, 0⟩, ⟨2, 234, 3, 2931823, 5601749, 0, 0, 0⟩]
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
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_292_87_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_231_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_231_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 8 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 8 6 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p8

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 240989⟩
  | 2 => ⟨239, 75, 34, 3200000, 240686⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 270, 6, 1170933, 2000790, 6367944275, 5006798391, 0⟩, ⟨1, 214, 4, 2000791, 3099829, 0, 0, 0⟩, ⟨2, 236, 3, 3099830, 5601749, 0, 0, 0⟩]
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
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_291_87_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_230_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_230_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 9 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 9 6 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 14457⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 241184⟩
  | _ => ⟨384, 128, 62, 4200000, 14457⟩
private def bonds : List AQInterval := [⟨0, 340, 8, 1302004, 1728438, 87307160472, 82995614226, 0⟩, ⟨1, 211, 4, 1728439, 2611115, 37750700735, 37273309241, 0⟩, ⟨2, 189, 2, 2611116, 5601749, 185097238380, 184930711569, 0⟩]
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
  | 0 => (baseRank_122_60, tailRank_122_60)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | _ => (baseRank_122_60, tailRank_122_60)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => rank_eq_122_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1206702, 261226644, 95472320, 66850155834)
  | 1 => (245157, 32167190, 10946067, 5027267608)
  | 2 => (245157, 32167190, 10946067, 5027267608)
  | _ => (1206702, 261226644, 95472320, 66850155834)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_374_122_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_229_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_229_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 10 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 6 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 240953⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 278, 6, 1433075, 2100752, 28887747238, 27303581994, 0⟩, ⟨1, 218, 4, 2100753, 3082649, 0, 0, 0⟩, ⟨2, 209, 2, 3082650, 5601749, 0, 0, 0⟩]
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
  | 0 => (570400, 96811025, 34737130, 19463990925)
  | 1 => (243903, 31880024, 10888724, 4961506594)
  | 2 => (243903, 31880024, 10888724, 4961506594)
  | _ => (570400, 96811025, 34737130, 19463990925)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_294_94_45.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_228_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_228_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 11 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 6 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 240989⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 257, 5, 1564146, 2429154, 19575496821, 18603359361, 0⟩, ⟨1, 212, 3, 2429155, 3801729, 92665006975, 92418079724, 0⟩, ⟨2, 233, 3, 3801730, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_82_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_82_41)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_82_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_82_41)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_82_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (409248, 63788151, 21787318, 11837991879)
  | 1 => (242649, 31594112, 10831381, 4896318658)
  | 2 => (242649, 31594112, 10831381, 4896318658)
  | _ => (409248, 63788151, 21787318, 11837991879)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 6) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_272_82_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_227_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_227_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 12 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 6 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 21431⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 241025⟩
  | _ => ⟨360, 122, 59, 4100000, 21431⟩
private def bonds : List AQInterval := [⟨0, 332, 7, 1695217, 2557427, 39351936000, 36146716800, 0⟩, ⟨1, 215, 3, 2557428, 3965510, 76613806975, 76368871076, 0⟩, ⟨2, 234, 3, 3965511, 5601749, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 13 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 6 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 21436⟩
  | 1 => ⟨239, 75, 34, 3200000, 241155⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 128, 62, 4200000, 21436⟩
private def bonds : List AQInterval := [⟨0, 350, 7, 1826288, 2585154, 105804310707, 103297459765, 0⟩, ⟨1, 219, 4, 2585155, 3810614, 0, 0, 0⟩, ⟨2, 244, 3, 3810615, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_122_60, tailRank_122_60)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | _ => (baseRank_122_60, tailRank_122_60)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => rank_eq_122_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1191330, 255500574, 94224748, 64717175544)
  | 1 => (240141, 31026050, 10716695, 4767651988)
  | 2 => (240141, 31026050, 10716695, 4767651988)
  | _ => (1191330, 255500574, 94224748, 64717175544)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_370_122_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_225_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_225_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 14 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 6 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 21440⟩
  | 1 => ⟨239, 75, 34, 3200000, 107340⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 128, 62, 4200000, 21440⟩
private def bonds : List AQInterval := [⟨0, 353, 7, 1957359, 2786462, 64288315413, 60516856701, 0⟩, ⟨1, 225, 4, 2786463, 4070437, 0, 0, 0⟩, ⟨2, 245, 3, 4070438, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_122_60, tailRank_122_60)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | _ => (baseRank_122_60, tailRank_122_60)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => rank_eq_122_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1187487, 254078664, 93912855, 64191068844)
  | 1 => (238887, 30743900, 10659352, 4704168238)
  | 2 => (238887, 30743900, 10659352, 4704168238)
  | _ => (1187487, 254078664, 93912855, 64191068844)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_369_122_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_224_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_224_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 15 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 6 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 2117⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨360, 122, 59, 4100000, 2117⟩
private def bonds : List AQInterval := [⟨0, 335, 6, 2088430, 2896655, 263129173894, 261227430749, 0⟩, ⟨1, 220, 3, 2896656, 4178934, 42457011349, 42218049506, 0⟩, ⟨1, 247, 3, 4178935, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_116_57, tailRank_116_57)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | _ => (baseRank_116_57, tailRank_116_57)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => rank_eq_116_57.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (998760, 199741270, 75043677, 47090300050)
  | 1 => (237633, 30463004, 10602009, 4641247534)
  | _ => (998760, 199741270, 75043677, 47090300050)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_344_116_57.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_223_69_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 16 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 16 6 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 31920⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨360, 122, 59, 4100000, 31920⟩
private def bonds : List AQInterval := [⟨0, 335, 6, 2219501, 3040017, 131494707891, 129658907637, 0⟩, ⟨1, 227, 3, 3040018, 4376974, 56943380955, 56690555475, 0⟩, ⟨1, 249, 3, 4376975, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_116_57, tailRank_116_57)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | _ => (baseRank_116_57, tailRank_116_57)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => rank_eq_116_57.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (995280, 198544150, 74775166, 46678490770)
  | 1 => (236379, 30183362, 10544666, 4578887368)
  | _ => (995280, 198544150, 74775166, 46678490770)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_343_116_57.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_222_69_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 17 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 6 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 21432⟩
  | 1 => ⟨239, 75, 34, 3200000, 240989⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 128, 62, 4200000, 21432⟩
private def bonds : List AQInterval := [⟨0, 360, 6, 2350572, 3205067, 239768347196, 237580919675, 0⟩, ⟨1, 223, 3, 3205068, 4589059, 26396211349, 26159242049, 0⟩, ⟨2, 250, 3, 4589060, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_122_60, tailRank_122_60)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | _ => (baseRank_122_60, tailRank_122_60)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => rank_eq_122_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1175958, 249835992, 92977176, 62629757862)
  | 1 => (235125, 29904974, 10487323, 4517085232)
  | 2 => (235125, 29904974, 10487323, 4517085232)
  | _ => (1175958, 249835992, 92977176, 62629757862)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_366_122_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_221_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_221_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 18 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 18 6 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 128, 62, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 358, 6, 2481643, 2813062, 224375396739, 222209092794, 0⟩, ⟨1, 218, 3, 2813063, 3831366, 60367406975, 60124486645, 0⟩, ⟨1, 208, 2, 3831367, 5601749, 110695919552, 110445832316, 0⟩]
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
  | 0 => (baseRank_122_60, tailRank_122_60)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | _ => (baseRank_122_60, tailRank_122_60)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => rank_eq_122_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1172115, 248429454, 92665283, 62114964954)
  | 1 => (233871, 29627840, 10429980, 4455838618)
  | _ => (1172115, 248429454, 92665283, 62114964954)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_365_122_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_220_69_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 19 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 19 6 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 1500⟩
  | 1 => ⟨284, 88, 43, 2000000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 241169⟩
  | 3 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨384, 128, 62, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 363, 6, 2612714, 2661553, 105015621579, 102870461457, 0⟩, ⟨1, 266, 4, 2661554, 3488242, 28057907693, 27277736819, 0⟩, ⟨2, 219, 3, 3488243, 5239545, 0, 0, 0⟩, ⟨3, 261, 3, 5239546, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_43.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_284_88_43.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_60, tailRank_122_60)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_82_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_82_41)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | _ => (baseRank_122_60, tailRank_122_60)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => rank_eq_122_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_82_41.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1168272, 247026759, 92353390, 61602981279)
  | 1 => (395136, 59999079, 21018158, 10820551959)
  | 2 => (232617, 29351960, 10372637, 4395145018)
  | 3 => (232617, 29351960, 10372637, 4395145018)
  | _ => (1168272, 247026759, 92353390, 61602981279)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_364_122_60.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_264_82_41.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_219_69_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_219_69_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2601 2900 5601749 (384, 128, 62, 4200000) 20 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 6 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 241150⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 271, 4, 2743785, 3670215, 16278455483, 15500622830, 0⟩, ⟨1, 223, 3, 3670216, 5484008, 0, 0, 0⟩, ⟨2, 262, 3, 5484009, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_82_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_82_41)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_82_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_82_41)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_82_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (393372, 59533383, 20922013, 10697608215)
  | 1 => (231363, 29077334, 10315294, 4335001924)
  | 2 => (231363, 29077334, 10315294, 4335001924)
  | _ => (393372, 59533383, 20922013, 10697608215)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 6) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_263_82_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_218_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_218_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 21 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 6 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 31925⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨360, 122, 59, 4100000, 31925⟩
private def bonds : List AQInterval := [⟨0, 339, 5, 2874856, 3829990, 193229239039, 191717426912, 0⟩, ⟨1, 209, 2, 3829991, 5601749, 116623620744, 116458587447, 0⟩]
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
  | 0 => (baseRank_116_57, tailRank_116_57)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | _ => (baseRank_116_57, tailRank_116_57)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => rank_eq_116_57.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (977880, 192610750, 73432611, 44655166570)
  | 1 => (230109, 28803962, 10257951, 4275406828)
  | _ => (977880, 192610750, 73432611, 44655166570)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_338_116_57.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_217_69_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 22 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 6 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 71234⟩
  | 1 => ⟨239, 75, 34, 3200000, 240949⟩
  | 2 => ⟨239, 75, 34, 3200000, 241135⟩
  | _ => ⟨360, 122, 59, 4100000, 71234⟩
private def bonds : List AQInterval := [⟨0, 342, 5, 3005927, 3802444, 211014982599, 209479041606, 0⟩, ⟨1, 235, 3, 3802445, 5417460, 0, 0, 0⟩, ⟨2, 253, 3, 5417461, 5601749, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 23 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 6 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 47615⟩
  | 1 => ⟨239, 75, 34, 3200000, 160716⟩
  | _ => ⟨384, 128, 62, 4200000, 47615⟩
private def bonds : List AQInterval := [⟨0, 361, 5, 3136998, 4072450, 315839769871, 314051153861, 0⟩, ⟨1, 241, 3, 4072451, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_122_60, tailRank_122_60)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | _ => (baseRank_122_60, tailRank_122_60)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => rank_eq_122_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1152900, 241454409, 91105818, 59582985189)
  | 1 => (227601, 28260980, 10143265, 4157850598)
  | _ => (1152900, 241454409, 91105818, 59582985189)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_360_122_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_215_69_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 24 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 6 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 47634⟩
  | 1 => ⟨239, 75, 34, 3200000, 31995⟩
  | _ => ⟨384, 128, 62, 4200000, 47634⟩
private def bonds : List AQInterval := [⟨0, 360, 5, 3268069, 4211034, 171305295201, 169580097162, 0⟩, ⟨1, 244, 3, 4211035, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_122_60, tailRank_122_60)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | _ => (baseRank_122_60, tailRank_122_60)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => rank_eq_122_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1149057, 240070929, 90793925, 59084932389)
  | 1 => (226347, 27991370, 10085922, 4099884448)
  | _ => (1149057, 240070929, 90793925, 59084932389)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_359_122_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_214_69_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 25 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 6 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p25

namespace p26
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 241161⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 231, 3, 3399140, 4179530, 18773789579, 18529123243, 0⟩, ⟨1, 231, 3, 4179531, 5601749, 0, 0, 0⟩]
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
  | 0 => (225093, 27723014, 10028579, 4042456264)
  | 1 => (225093, 27723014, 10028579, 4042456264)
  | _ => (225093, 27723014, 10028579, 4042456264)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 26) (b.w - 6) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_213_69_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_213_69_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 26 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 26 6 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p26

namespace p27
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 3093⟩
  | 1 => ⟨239, 75, 34, 3200000, 71691⟩
  | _ => ⟨239, 75, 34, 3200000, 3093⟩
private def bonds : List AQInterval := [⟨0, 236, 3, 3530211, 4696523, 6200980955, 5954450704, 0⟩, ⟨1, 237, 3, 4696524, 5601749, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 27 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 27 6 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p27

namespace p28
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 106548⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 128, 62, 4200000, 106548⟩
private def bonds : List AQInterval := [⟨0, 370, 5, 3661282, 4705367, 0, 0, 0⟩, ⟨1, 228, 2, 4705368, 5601749, 80508394494, 80337420489, 0⟩]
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
  | 0 => (baseRank_122_60, tailRank_122_60)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | _ => (baseRank_122_60, tailRank_122_60)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => rank_eq_122_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1137528, 235943547, 89858246, 57607321947)
  | 1 => (222585, 27190064, 9913893, 3929203762)
  | _ => (1137528, 235943547, 89858246, 57607321947)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 28) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_356_122_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_211_69_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 28 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 28 6 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p28

namespace p29
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 106554⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 128, 62, 4200000, 106554⟩
private def bonds : List AQInterval := [⟨0, 373, 5, 3792353, 4268632, 0, 0, 0⟩, ⟨1, 217, 2, 4268633, 5601749, 103020409025, 102852410932, 0⟩]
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
  | 0 => (baseRank_122_60, tailRank_122_60)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | _ => (baseRank_122_60, tailRank_122_60)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => rank_eq_122_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1133685, 234575439, 89546353, 57120275499)
  | 1 => (221331, 26925470, 9856550, 3873374428)
  | _ => (1133685, 234575439, 89546353, 57120275499)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 29) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_355_122_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_210_69_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 29 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 29 6 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p29

namespace p30
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 1500⟩
  | 1 => ⟨384, 128, 62, 4200000, 106651⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 128, 62, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 376, 5, 3923424, 4049495, 0, 0, 0⟩, ⟨1, 347, 4, 4049496, 5191756, 320620532950, 319293207517, 0⟩, ⟨2, 232, 2, 5191757, 5601749, 56431594494, 56263607517, 0⟩]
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
  | 0 => (baseRank_122_60, tailRank_122_60)
  | 1 => (baseRank_122_60, tailRank_122_60)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | _ => (baseRank_122_60, tailRank_122_60)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => rank_eq_122_60.symm
  | 1, _ => rank_eq_122_60.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1129842, 233211174, 89234460, 56635961424)
  | 1 => (1129842, 233211174, 89234460, 56635961424)
  | 2 => (220077, 26662130, 9799207, 3818073028)
  | _ => (1129842, 233211174, 89234460, 56635961424)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 30) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_354_122_60.symm
  | 1, _ => groupStats_354_122_60.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_209_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 30 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 30 6 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p30

namespace p31
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | 1 => ⟨239, 75, 34, 3200000, 241242⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 194, 2, 4054495, 4920492, 47074998385, 46886334822, 0⟩, ⟨1, 212, 2, 4920493, 5601749, 20706847200, 20564216613, 0⟩]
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
  | 0, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_179_65_29.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_208_69_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 31 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 31 6 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | 1 => ⟨239, 75, 34, 3200000, 241341⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 200, 2, 4185566, 5443283, 36933738048, 36746332635, 0⟩, ⟨1, 213, 2, 5443284, 5601749, 0, 0, 0⟩]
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
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_207_69_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 32 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 32 6 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p32

namespace p33
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 71258⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 128, 62, 4200000, 71258⟩
private def bonds : List AQInterval := [⟨0, 355, 4, 4316637, 5336844, 159138932950, 157826871373, 0⟩, ⟨1, 234, 2, 5336845, 5601749, 44133994494, 43967533188, 0⟩]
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
  | 0 => (baseRank_122_60, tailRank_122_60)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | _ => (baseRank_122_60, tailRank_122_60)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => rank_eq_122_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1118313, 229141437, 88298781, 55199336577)
  | 1 => (216315, 25879634, 9627178, 3655311352)
  | _ => (1118313, 229141437, 88298781, 55199336577)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 33) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_351_122_60.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_206_69_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 33 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 33 6 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p33

namespace p34
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 71270⟩
  | _ => ⟨384, 128, 62, 4200000, 71270⟩
private def bonds : List AQInterval := [⟨0, 356, 4, 4447708, 5601749, 168693916072, 167374250754, 0⟩]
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
  | 0 => (baseRank_122_60, tailRank_122_60)
  | _ => (baseRank_122_60, tailRank_122_60)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => rank_eq_122_60.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1114470, 227792544, 87986888, 54725875134)
  | _ => (1114470, 227792544, 87986888, 54725875134)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 34) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_350_122_60.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 34 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 34 6 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p34

namespace p35
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 106640⟩
  | _ => ⟨384, 128, 62, 4200000, 106640⟩
private def bonds : List AQInterval := [⟨0, 360, 4, 4578779, 5601749, 87990916072, 86678879109, 0⟩]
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
  | 0 => (baseRank_122_60, tailRank_122_60)
  | _ => (baseRank_122_60, tailRank_122_60)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => rank_eq_122_60.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1110627, 226447494, 87674995, 54255107634)
  | _ => (1110627, 226447494, 87674995, 54255107634)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 35) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_349_122_60.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 35 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 35 6 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p35

namespace p36
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 159704⟩
  | _ => ⟨384, 128, 62, 4200000, 159704⟩
private def bonds : List AQInterval := [⟨0, 363, 4, 4709850, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_122_60, tailRank_122_60)
  | _ => (baseRank_122_60, tailRank_122_60)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => rank_eq_122_60.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1106784, 225106287, 87363102, 53787026391)
  | _ => (1106784, 225106287, 87363102, 53787026391)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 36) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_348_122_60.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 36 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 36 6 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p36

namespace p37
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 21487⟩
  | _ => ⟨384, 128, 62, 4200000, 21487⟩
private def bonds : List AQInterval := [⟨0, 359, 4, 4840921, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_122_60, tailRank_122_60)
  | _ => (baseRank_122_60, tailRank_122_60)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => rank_eq_122_60.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1102941, 223768923, 87051209, 53321623719)
  | _ => (1102941, 223768923, 87051209, 53321623719)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 37) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_347_122_60.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 37 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 37 6 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p37

namespace p38
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 227, 2, 4971992, 5601749, 59004403193, 58839550531, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 38 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 38 6 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p38

namespace p39
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 230, 2, 5103063, 5601749, 49366000286, 49201189309, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 39 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 39 6 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p39

namespace p40
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 232, 2, 5234134, 5601749, 37327600286, 37164282823, 0⟩]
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
  | 0, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_199_69_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 40 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 40 6 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p40

namespace p41
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 237, 2, 5365205, 5601749, 48252385870, 48081989897, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 41 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 41 6 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p41

theorem choose (d : Nat) (hd : 6 - 2 ≤ d) (hdHi : d ≤ 41)
    (hLive : lamStartExact d 6 2601 2900 ≤ 5601749) (hReg : Regular d 6 2) : HasBook d 6 2 := by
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

end Koala7000.Anchor25QCert.W11Regular7040

end BundlePiece4
