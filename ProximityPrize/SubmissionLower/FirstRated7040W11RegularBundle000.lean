import ProximityPrize.SubmissionLower.FirstRated7040HighRouteCacheBundle000
import ProximityPrize.SubmissionLower.FirstRated7040RegularTailCacheBundle000
import ProximityPrize.SubmissionLower.FirstRated7040RegularTailCacheBundle002
import ProximityPrize.SubmissionLower.FirstRated7040RegularTailCacheBundle005
import ProximityPrize.SubmissionLower.FirstRated7040TailLowCacheBundle000
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle000
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle001
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle002
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle003
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle004
import ProximityPrize.SubmissionLower.FirstRated7040W11RegularCacheBundle001
import ProximityPrize.SubmissionLower.FirstRated7040W11RegularCacheBundle002
import ProximityPrize.SubmissionLower.FirstRated7040W11RegularCacheBundle003
import ProximityPrize.SubmissionLower.FirstRated7040W11RegularCacheBundle004
import ProximityPrize.SubmissionLower.FirstRated7040W11RegularCacheBundle006
import ProximityPrize.SubmissionLower.FirstRated7040W11RegularCacheBundle007
import ProximityPrize.SubmissionLower.FirstRated7040W11RegularCacheBundle008
import ProximityPrize.SubmissionLower.FirstRated7040W11RegularCore
import ProximityPrize.SubmissionLower.FirstRated7040W11RegularCacheBundle005
import ProximityPrize.SubmissionLower.FirstRated7040RegularHighCacheBundle002
import ProximityPrize.SubmissionLower.FirstRated7040RegularTailCacheBundle001
import ProximityPrize.SubmissionLower.FirstRated7040W11RegularCacheBundle000
import ProximityPrize.SubmissionLower.FirstRated7040RegularTailCacheBundle003
import ProximityPrize.SubmissionLower.FirstRated7040RegularTailCacheBundle004

section BundlePiece0

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.W11Regular7040

namespace R10H1

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 21443⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 207, 3, 1159329, 1677059, 0, 0, 0⟩, ⟨1, 197, 3, 1677060, 2755201, 0, 0, 0⟩, ⟨0, 173, 1, 2755202, 5601749, 223055822865, 222957827385, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_33)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_33)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (222717, 29126746, 9404230, 4561214614)
  | 1 => (222717, 29126746, 9404230, 4561214614)
  | _ => (222717, 29126746, 9404230, 4561214614)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 10) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_230_65_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_230_65_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 9 10 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 9 10 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 106363⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 128, 62, 4200000, 106363⟩
private def bonds : List AQInterval := [⟨0, 324, 5, 1290400, 2549968, 213752225295, 211042462095, 0⟩, ⟨1, 202, 2, 2549969, 4352888, 83471600286, 83302558083, 0⟩, ⟨1, 222, 2, 4352889, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_118_61, tailRank_118_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_33)
  | _ => (baseRank_118_61, tailRank_118_61)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 1)
  | 0, _ => rank_eq_118_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1137600, 245210700, 87145360, 62661800700)
  | 1 => (221595, 28868686, 9355797, 4501860814)
  | _ => (1137600, 245210700, 87145360, 62661800700)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 10) (b.u - 1)
  | 0, _ => groupStats_374_118_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_229_65_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 10 10 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 10 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 1500⟩
  | 1 => ⟨384, 128, 62, 4200000, 71304⟩
  | 2 => ⟨239, 75, 34, 3200000, 241039⟩
  | _ => ⟨384, 128, 62, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 326, 5, 1421471, 2147119, 95971132534, 93272502451, 0⟩, ⟨1, 299, 4, 2147120, 3409991, 396821200482, 395513482482, 0⟩, ⟨2, 205, 2, 3409992, 5601749, 19682820744, 19529814165, 0⟩]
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
  | 0 => (baseRank_118_61, tailRank_118_61)
  | 1 => (baseRank_118_61, tailRank_118_61)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_33)
  | _ => (baseRank_118_61, tailRank_118_61)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 1)
  | 0, _ => rank_eq_118_61.symm
  | 1, _ => rank_eq_118_61.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1134000, 243864300, 86862750, 62158247100)
  | 1 => (1134000, 243864300, 86862750, 62158247100)
  | 2 => (220473, 28611748, 9307364, 4443022012)
  | _ => (1134000, 243864300, 86862750, 62158247100)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 10) (b.u - 1)
  | 0, _ => groupStats_373_118_61.symm
  | 1, _ => groupStats_373_118_61.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_228_65_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 11 10 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 10 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 6711⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨384, 128, 62, 4200000, 6711⟩
private def bonds : List AQInterval := [⟨0, 321, 5, 1552542, 3169593, 32312225295, 29619612495, 0⟩, ⟨1, 179, 1, 3169594, 5601749, 218601416985, 218501639769, 0⟩]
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
  | 0 => (baseRank_118_61, tailRank_118_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_33)
  | _ => (baseRank_118_61, tailRank_118_61)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 1)
  | 0, _ => rank_eq_118_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1130400, 242521500, 86580140, 61657382700)
  | 1 => (219351, 28355932, 9258931, 4384695964)
  | _ => (1130400, 242521500, 86580140, 61657382700)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 10) (b.u - 1)
  | 0, _ => groupStats_372_118_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_227_65_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 12 10 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 10 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 245, 3, 1683613, 3355714, 32039288071, 31451977238, 0⟩, ⟨1, 179, 1, 3355715, 5601749, 208943818455, 208845822975, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_78_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_78_42)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_78_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_78_42)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_78_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (372800, 57570800, 18898620, 10626650800)
  | 1 => (218229, 28101238, 9210498, 4326880426)
  | _ => (372800, 57570800, 18898620, 10626650800)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 10) (b.u - 1)
  | 0, _ => groupStats_271_78_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_226_65_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 13 10 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 10 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 248, 3, 1814684, 3512318, 20645941721, 20060892467, 0⟩, ⟨1, 179, 1, 3512319, 5601749, 199286219925, 199190006181, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_78_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_78_42)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_78_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_78_42)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_78_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (371200, 57137200, 18815680, 10509145200)
  | 1 => (217107, 27847666, 9162065, 4269573154)
  | _ => (371200, 57137200, 18815680, 10509145200)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 10) (b.u - 1)
  | 0, _ => groupStats_270_78_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_225_65_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 14 10 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 10 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 250, 3, 1945755, 3644332, 6885021389, 6302703678, 0⟩, ⟨1, 217, 2, 3644333, 5601749, 23394791610, 23229758313, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_78_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_78_42)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_78_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_78_42)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_78_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (369600, 56705200, 18732740, 10392505200)
  | 1 => (215985, 27595216, 9113632, 4212771904)
  | _ => (369600, 56705200, 18732740, 10392505200)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 10) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_269_78_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_224_65_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 15 10 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 10 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 241009⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 259, 3, 2076826, 3461858, 102973421501, 102280468430, 0⟩, ⟨1, 207, 2, 3461859, 5601749, 22450814877, 22295135694, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_83_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_83_42)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_83_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_83_42)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_83_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (439761, 71299375, 23716693, 13798746913)
  | 1 => (214863, 27343888, 9065199, 4156474432)
  | _ => (439761, 71299375, 23716693, 13798746913)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 10) (b.u - 1)
  | 0, _ => groupStats_284_83_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_223_65_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 16 10 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 16 10 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 264, 3, 2207897, 3723185, 82654212771, 81963780552, 0⟩, ⟨1, 212, 2, 3723186, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_83_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_83_42)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_83_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_83_42)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_83_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (437955, 70786471, 23617062, 13653082177)
  | 1 => (213741, 27093682, 9016766, 4100678494)
  | _ => (437955, 70786471, 23617062, 13653082177)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 10) (b.u - 1)
  | 0, _ => groupStats_283_83_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_222_65_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 17 10 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 10 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 31892⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨360, 122, 59, 4100000, 31892⟩
private def bonds : List AQInterval := [⟨0, 323, 4, 2338968, 3904386, 199191205074, 197903531604, 0⟩, ⟨1, 214, 2, 3904387, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_112_58, tailRank_112_58)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_33)
  | _ => (baseRank_112_58, tailRank_112_58)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 1)
  | 0, _ => rank_eq_112_58.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (932463, 184680741, 67712428, 43229280339)
  | 1 => (212619, 26844598, 8968333, 4045381846)
  | _ => (932463, 184680741, 67712428, 43229280339)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 10) (b.u - 1)
  | 0, _ => groupStats_342_112_58.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_221_65_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 18 10 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 18 10 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 71156⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨360, 122, 59, 4100000, 71156⟩
private def bonds : List AQInterval := [⟨0, 326, 4, 2470039, 4063773, 156082392000, 154237902210, 0⟩, ⟨1, 212, 2, 4063774, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_112_58, tailRank_112_58)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_33)
  | _ => (baseRank_112_58, tailRank_112_58)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 1)
  | 0, _ => rank_eq_112_58.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (929214, 183569583, 67470368, 42849264303)
  | 1 => (211497, 26596636, 8919900, 3990582244)
  | _ => (929214, 183569583, 67470368, 42849264303)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 10) (b.u - 1)
  | 0, _ => groupStats_341_112_58.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_220_65_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 19 10 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 19 10 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 47573⟩
  | 1 => ⟨239, 75, 34, 3200000, 241076⟩
  | _ => ⟨384, 128, 62, 4200000, 47573⟩
private def bonds : List AQInterval := [⟨0, 342, 4, 2601110, 4199482, 320989682788, 319483608105, 0⟩, ⟨1, 212, 2, 4199483, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_118_61, tailRank_118_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_33)
  | _ => (baseRank_118_61, tailRank_118_61)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 1)
  | 0, _ => rank_eq_118_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1101600, 231908700, 84319260, 57746414700)
  | 1 => (210375, 26349796, 8871467, 3936277444)
  | _ => (1101600, 231908700, 84319260, 57746414700)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 10) (b.u - 1)
  | 0, _ => groupStats_364_118_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_219_65_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 20 10 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 10 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 31901⟩
  | 1 => ⟨239, 75, 34, 3200000, 241099⟩
  | _ => ⟨384, 128, 62, 4200000, 31901⟩
private def bonds : List AQInterval := [⟨0, 339, 4, 2732181, 4299025, 210693597801, 209243608896, 0⟩, ⟨1, 212, 2, 4299026, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_118_61, tailRank_118_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_33)
  | _ => (baseRank_118_61, tailRank_118_61)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 1)
  | 0, _ => rank_eq_118_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1098000, 230598300, 84036650, 57269429100)
  | 1 => (209253, 26104078, 8823034, 3882465202)
  | _ => (1098000, 230598300, 84036650, 57269429100)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 10) (b.u - 1)
  | 0, _ => groupStats_363_118_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_218_65_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 21 10 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 10 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 71133⟩
  | 1 => ⟨239, 75, 34, 3200000, 241084⟩
  | _ => ⟨384, 128, 62, 4200000, 71133⟩
private def bonds : List AQInterval := [⟨0, 343, 4, 2863252, 4322281, 219385780236, 217213396236, 0⟩, ⟨1, 213, 2, 4322282, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_118_61, tailRank_118_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_33)
  | _ => (baseRank_118_61, tailRank_118_61)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 1)
  | 0, _ => rank_eq_118_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1094400, 229291500, 83754040, 56795060700)
  | 1 => (208131, 25859482, 8774601, 3829143274)
  | _ => (1094400, 229291500, 83754040, 56795060700)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 10) (b.u - 1)
  | 0, _ => groupStats_362_118_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_217_65_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 22 10 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 10 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 71139⟩
  | 1 => ⟨239, 75, 34, 3200000, 240999⟩
  | _ => ⟨384, 128, 62, 4200000, 71139⟩
private def bonds : List AQInterval := [⟨0, 345, 4, 2994323, 4041629, 143552364770, 141620542236, 0⟩, ⟨1, 214, 2, 4041630, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_118_61, tailRank_118_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_33)
  | _ => (baseRank_118_61, tailRank_118_61)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 1)
  | 0, _ => rank_eq_118_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1090800, 227988300, 83471430, 56323302300)
  | 1 => (207009, 25616008, 8726168, 3776309416)
  | _ => (1090800, 227988300, 83471430, 56323302300)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 10) (b.u - 1)
  | 0, _ => groupStats_361_118_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_216_65_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 23 10 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 10 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 106453⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 128, 62, 4200000, 106453⟩
private def bonds : List AQInterval := [⟨0, 348, 4, 3125394, 4664048, 63126581270, 61683978153, 0⟩, ⟨1, 216, 2, 4664049, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_118_61, tailRank_118_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_33)
  | _ => (baseRank_118_61, tailRank_118_61)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 1)
  | 0, _ => rank_eq_118_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1087200, 226688700, 83188820, 55854146700)
  | 1 => (205887, 25373656, 8677735, 3723961384)
  | _ => (1087200, 226688700, 83188820, 55854146700)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 10) (b.u - 1)
  | 0, _ => groupStats_360_118_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_215_65_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 24 10 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 10 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 71132⟩
  | 1 => ⟨239, 75, 34, 3200000, 241122⟩
  | _ => ⟨384, 128, 62, 4200000, 71132⟩
private def bonds : List AQInterval := [⟨0, 352, 4, 3256465, 4758090, 0, 0, 0⟩, ⟨1, 216, 2, 4758091, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_118_61, tailRank_118_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_33)
  | _ => (baseRank_118_61, tailRank_118_61)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 1)
  | 0, _ => rank_eq_118_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1083600, 225392700, 82906210, 55387586700)
  | 1 => (204765, 25132426, 8629302, 3672096934)
  | _ => (1083600, 225392700, 82906210, 55387586700)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 10) (b.u - 1)
  | 0, _ => groupStats_359_118_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_214_65_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 25 10 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 10 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p25

namespace p26
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 241073⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 289, 3, 3387536, 4635689, 0, 0, 0⟩, ⟨1, 217, 2, 4635690, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_90_46, Koala7000.Anchor25QCert.UpperLow7040.tailRank_90_46)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_90_46, Koala7000.Anchor25QCert.UpperLow7040.tailRank_90_46)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_90_46.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (497260, 80183175, 29008635, 15305289855)
  | 1 => (203643, 24892318, 8580869, 3620713822)
  | _ => (497260, 80183175, 29008635, 15305289855)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 26) (b.w - 10) (b.u - 1)
  | 0, _ => groupStats_279_90_46.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_213_65_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 26 10 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 26 10 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p26

namespace p27
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 215, 2, 3518607, 4105427, 33461991610, 33295709351, 0⟩, ⟨1, 223, 2, 4105428, 5601749, 4498785870, 4333818078, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_33)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_33)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (202521, 24653332, 8532436, 3569809804)
  | 1 => (202521, 24653332, 8532436, 3569809804)
  | _ => (202521, 24653332, 8532436, 3569809804)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 27) (b.w - 10) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_212_65_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_212_65_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 27 10 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 27 10 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p27

namespace p28
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 2329⟩
  | _ => ⟨239, 75, 34, 3200000, 2329⟩
private def bonds : List AQInterval := [⟨0, 218, 2, 3649678, 5601749, 24050788735, 23884532678, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (201399, 24415468, 8484003, 3519382636)
  | _ => (201399, 24415468, 8484003, 3519382636)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 28) (b.w - 10) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_211_65_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 28 10 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 28 10 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p28

namespace p29
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 2329⟩
  | _ => ⟨239, 75, 34, 3200000, 2329⟩
private def bonds : List AQInterval := [⟨0, 220, 2, 3780749, 5601749, 13279588735, 13114668980, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (200277, 24178726, 8435570, 3469430074)
  | _ => (200277, 24178726, 8435570, 3469430074)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 29) (b.w - 10) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_210_65_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 29 10 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 29 10 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p29

namespace p30
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 2329⟩
  | _ => ⟨239, 75, 34, 3200000, 2329⟩
private def bonds : List AQInterval := [⟨0, 221, 2, 3911820, 5601749, 6767404650, 6530211045, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (199155, 23943106, 8387137, 3419949874)
  | _ => (199155, 23943106, 8387137, 3419949874)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 30) (b.w - 10) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_209_65_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 30 10 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 30 10 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p30

namespace p31
private def book : Nat → BankSpec
  | 0 => ⟨255, 74, 34, 3200000, 2329⟩
  | _ => ⟨255, 74, 34, 3200000, 2329⟩
private def bonds : List AQInterval := [⟨0, 233, 2, 4042891, 5601749, 6402571470, 6152250663, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_74_34, Koala7000.Anchor25QCert.RegularTail7040.tailRank_74_34)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_74_34, Koala7000.Anchor25QCert.RegularTail7040.tailRank_74_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_74_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (314265, 45709055, 15059380, 7942209835)
  | _ => (314265, 45709055, 15059380, 7942209835)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_255_74_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_33, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_33)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_33, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (210177, 26803920, 8736112, 4089709008)
  | _ => (210177, 26803920, 8736112, 4089709008)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 31) (b.w - 10) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_224_64_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 31 10 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 31 10 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨223, 83, 38, 3200000, 2306⟩
  | _ => ⟨223, 83, 38, 3200000, 2306⟩
private def bonds : List AQInterval := [⟨0, 214, 2, 4173962, 5601749, 2034750477, 1856037354, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_83_38, Koala7000.Anchor25QCert.HighRoute7040.tailRank_83_38)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_83_38, Koala7000.Anchor25QCert.HighRoute7040.tailRank_83_38)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_83_38.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (327405, 43027595, 17461470, 6612745295)
  | _ => (327405, 43027595, 17461470, 6612745295)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_223_83_38.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_73_37, Koala7000.Anchor25QCert.RegularTail7040.tailRank_73_37)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_73_37, Koala7000.Anchor25QCert.RegularTail7040.tailRank_73_37)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_73_37.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (218633, 24704826, 10274345, 3257581084)
  | _ => (218633, 24704826, 10274345, 3257581084)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 32) (b.w - 10) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_191_73_37.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 32 10 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 32 10 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p32

namespace p33
private def book : Nat → BankSpec
  | 0 => ⟨223, 83, 38, 3200000, 2306⟩
  | 1 => ⟨360, 122, 59, 4100000, 2353⟩
  | _ => ⟨223, 83, 38, 3200000, 2306⟩
private def bonds : List AQInterval := [⟨0, 214, 2, 4305033, 4435684, 0, 0, 0⟩, ⟨1, 322, 3, 4435685, 5601749, 51724812025, 50347771214, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_83_38, Koala7000.Anchor25QCert.HighRoute7040.tailRank_83_38)
  | 1 => (baseRank_122_59, tailRank_122_59)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_83_38, Koala7000.Anchor25QCert.HighRoute7040.tailRank_83_38)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_83_38.symm
  | 1, _ => rank_eq_122_59.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (327405, 43027595, 17461470, 6612745295)
  | 1 => (1152000, 241264960, 90996920, 59536356160)
  | _ => (327405, 43027595, 17461470, 6612745295)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_223_83_38.symm
  | 1, _ => groupStats_360_122_59.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_73_37, Koala7000.Anchor25QCert.RegularTail7040.tailRank_73_37)
  | 1 => (baseRank_112_58, tailRank_112_58)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_73_37, Koala7000.Anchor25QCert.RegularTail7040.tailRank_73_37)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_73_37.symm
  | 1, _ => rank_eq_112_58.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (217227, 24436280, 10206154, 3206288798)
  | 1 => (883728, 168354516, 64081528, 37759085244)
  | _ => (217227, 24436280, 10206154, 3206288798)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 33) (b.w - 10) (b.u - 1)
  | 0, _ => groupStats_190_73_37.symm
  | 1, _ => groupStats_327_112_58.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 33 10 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 33 10 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p33

namespace p34
private def book : Nat → BankSpec
  | 0 => ⟨267, 84, 38, 3200000, 2351⟩
  | _ => ⟨267, 84, 38, 3200000, 2351⟩
private def bonds : List AQInterval := [⟨0, 242, 2, 4436104, 5601749, 52386644767, 52159717979, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_84_38, Koala7000.Anchor25QCert.RegularTail7040.tailRank_84_38)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_84_38, Koala7000.Anchor25QCert.RegularTail7040.tailRank_84_38)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_84_38.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (414258, 63718135, 22467406, 11627995379)
  | _ => (414258, 63718135, 22467406, 11627995379)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_267_84_38.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.TailLow7040.baseRank_74_37, Koala7000.Anchor25QCert.TailLow7040.tailRank_74_37)
  | _ => (Koala7000.Anchor25QCert.TailLow7040.baseRank_74_37, Koala7000.Anchor25QCert.TailLow7040.tailRank_74_37)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.TailLow7040.rank_eq_74_37.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (284468, 38229539, 13640309, 6091723019)
  | _ => (284468, 38229539, 13640309, 6091723019)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 34) (b.w - 10) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_233_74_37.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 34 10 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 34 10 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p34

namespace p35
private def book : Nat → BankSpec
  | 0 => ⟨267, 84, 38, 3200000, 2351⟩
  | _ => ⟨267, 84, 38, 3200000, 2351⟩
private def bonds : List AQInterval := [⟨0, 241, 2, 4567175, 5601749, 32245855665, 32025754101, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_84_38, Koala7000.Anchor25QCert.RegularTail7040.tailRank_84_38)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_84_38, Koala7000.Anchor25QCert.RegularTail7040.tailRank_84_38)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_84_38.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (414258, 63718135, 22467406, 11627995379)
  | _ => (414258, 63718135, 22467406, 11627995379)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_267_84_38.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.TailLow7040.baseRank_74_37, Koala7000.Anchor25QCert.TailLow7040.tailRank_74_37)
  | _ => (Koala7000.Anchor25QCert.TailLow7040.baseRank_74_37, Koala7000.Anchor25QCert.TailLow7040.tailRank_74_37)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.TailLow7040.rank_eq_74_37.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (283024, 37893087, 13569306, 6013329703)
  | _ => (283024, 37893087, 13569306, 6013329703)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 35) (b.w - 10) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_232_74_37.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 35 10 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 35 10 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p35

namespace p36
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 47677⟩
  | _ => ⟨360, 122, 59, 4100000, 47677⟩
private def bonds : List AQInterval := [⟨0, 330, 3, 4698246, 5601749, 3819011655, 2949868686, 0⟩]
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
  | 0 => (baseRank_112_58, tailRank_112_58)
  | _ => (baseRank_112_58, tailRank_112_58)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 1)
  | 0, _ => rank_eq_112_58.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (873981, 165176994, 63355348, 36723206574)
  | _ => (873981, 165176994, 63355348, 36723206574)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 36) (b.w - 10) (b.u - 1)
  | 0, _ => groupStats_324_112_58.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 36 10 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 36 10 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p36

namespace p37
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 47678⟩
  | _ => ⟨360, 122, 59, 4100000, 47678⟩
private def bonds : List AQInterval := [⟨0, 332, 3, 4829317, 5601749, 14991488840, 14112206491, 0⟩]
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
  | 0 => (baseRank_112_58, tailRank_112_58)
  | _ => (baseRank_112_58, tailRank_112_58)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 1)
  | 0, _ => rank_eq_112_58.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (870732, 164124318, 63113288, 36382139550)
  | _ => (870732, 164124318, 63113288, 36382139550)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 37) (b.w - 10) (b.u - 1)
  | 0, _ => groupStats_323_112_58.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 37 10 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 37 10 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p37

namespace p38
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 3243⟩
  | _ => ⟨360, 122, 59, 4100000, 3243⟩
private def bonds : List AQInterval := [⟨0, 332, 3, 4960388, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_112_58, tailRank_112_58)
  | _ => (baseRank_112_58, tailRank_112_58)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 1)
  | 0, _ => rank_eq_112_58.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (867483, 163074891, 62871228, 36043174629)
  | _ => (867483, 163074891, 62871228, 36043174629)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 38) (b.w - 10) (b.u - 1)
  | 0, _ => groupStats_322_112_58.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 38 10 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 38 10 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p38

namespace p39
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 31947⟩
  | _ => ⟨360, 122, 59, 4100000, 31947⟩
private def bonds : List AQInterval := [⟨0, 336, 3, 5091459, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_112_58, tailRank_112_58)
  | _ => (baseRank_112_58, tailRank_112_58)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 1)
  | 0, _ => rank_eq_112_58.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (864234, 162028713, 62629168, 35706305313)
  | _ => (864234, 162028713, 62629168, 35706305313)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 39) (b.w - 10) (b.u - 1)
  | 0, _ => groupStats_321_112_58.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 39 10 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 39 10 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p39

namespace p40
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 14479⟩
  | _ => ⟨384, 128, 62, 4200000, 14479⟩
private def bonds : List AQInterval := [⟨0, 351, 3, 5222530, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_118_61, tailRank_118_61)
  | _ => (baseRank_118_61, tailRank_118_61)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 1)
  | 0, _ => rank_eq_118_61.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1029600, 206384700, 78667060, 48695762700)
  | _ => (1029600, 206384700, 78667060, 48695762700)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 40) (b.w - 10) (b.u - 1)
  | 0, _ => groupStats_344_118_61.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 40 10 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 40 10 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p40

namespace p41
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 1500⟩
  | _ => ⟨360, 122, 59, 4100000, 1500⟩
private def bonds : List AQInterval := [⟨0, 345, 3, 5353601, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_112_58, tailRank_112_58)
  | _ => (baseRank_112_58, tailRank_112_58)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 1)
  | 0, _ => rank_eq_112_58.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (857736, 159946104, 62145048, 35038827504)
  | _ => (857736, 159946104, 62145048, 35038827504)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 41) (b.w - 10) (b.u - 1)
  | 0, _ => groupStats_319_112_58.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 41 10 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 41 10 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p41

theorem choose (d : Nat) (hd : 10 - 1 ≤ d) (hdHi : d ≤ 41)
    (hLive : lamStartExact d 10 2601 2900 ≤ 5601749) (hReg : Regular d 10 1) : HasBook d 10 1 := by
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
  | _ + 42 => omega

end R10H1

end Koala7000.Anchor25QCert.W11Regular7040

end BundlePiece0

section BundlePiece1

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.W11Regular7040

namespace R10H2

namespace p8
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 31991⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 205, 3, 1028258, 1914640, 7458306975, 7102850643, 0⟩, ⟨1, 207, 3, 1914641, 3551256, 0, 0, 0⟩, ⟨0, 219, 2, 3551257, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_32)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_32)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (223839, 29385928, 9452663, 4621085656)
  | 1 => (223839, 29385928, 9452663, 4621085656)
  | _ => (223839, 29385928, 9452663, 4621085656)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 8) (b.w - 10) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_231_65_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_231_65_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 8 10 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 8 10 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p8

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 21443⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 207, 3, 1159329, 1677059, 0, 0, 0⟩, ⟨1, 197, 3, 1677060, 2755201, 0, 0, 0⟩, ⟨0, 173, 1, 2755202, 5601749, 223055822865, 222957827385, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_32)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_32)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (222717, 29126746, 9404230, 4561214614)
  | 1 => (222717, 29126746, 9404230, 4561214614)
  | _ => (222717, 29126746, 9404230, 4561214614)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 10) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_230_65_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_230_65_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 9 10 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 9 10 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 106363⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 128, 62, 4200000, 106363⟩
private def bonds : List AQInterval := [⟨0, 324, 5, 1290400, 2549968, 213752225295, 211042462095, 0⟩, ⟨1, 202, 2, 2549969, 4352888, 83471600286, 83302558083, 0⟩, ⟨1, 222, 2, 4352889, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_118_60, tailRank_118_60)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_32)
  | _ => (baseRank_118_60, tailRank_118_60)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 2)
  | 0, _ => rank_eq_118_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1137600, 245210700, 87145360, 62661800700)
  | 1 => (221595, 28868686, 9355797, 4501860814)
  | _ => (1137600, 245210700, 87145360, 62661800700)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 10) (b.u - 2)
  | 0, _ => groupStats_374_118_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_229_65_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 10 10 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 10 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 1500⟩
  | 1 => ⟨384, 128, 62, 4200000, 71304⟩
  | 2 => ⟨239, 75, 34, 3200000, 241039⟩
  | _ => ⟨384, 128, 62, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 326, 5, 1421471, 2147119, 95971132534, 93272502451, 0⟩, ⟨1, 299, 4, 2147120, 3409991, 396821200482, 395513482482, 0⟩, ⟨2, 205, 2, 3409992, 5601749, 19682820744, 19529814165, 0⟩]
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
  | 0 => (baseRank_118_60, tailRank_118_60)
  | 1 => (baseRank_118_60, tailRank_118_60)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_32)
  | _ => (baseRank_118_60, tailRank_118_60)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 2)
  | 0, _ => rank_eq_118_60.symm
  | 1, _ => rank_eq_118_60.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1134000, 243864300, 86862750, 62158247100)
  | 1 => (1134000, 243864300, 86862750, 62158247100)
  | 2 => (220473, 28611748, 9307364, 4443022012)
  | _ => (1134000, 243864300, 86862750, 62158247100)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 10) (b.u - 2)
  | 0, _ => groupStats_373_118_60.symm
  | 1, _ => groupStats_373_118_60.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_228_65_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 11 10 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 10 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 6711⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨384, 128, 62, 4200000, 6711⟩
private def bonds : List AQInterval := [⟨0, 321, 5, 1552542, 3169593, 32312225295, 29619612495, 0⟩, ⟨1, 179, 1, 3169594, 5601749, 218601416985, 218501639769, 0⟩]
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
  | 0 => (baseRank_118_60, tailRank_118_60)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_32)
  | _ => (baseRank_118_60, tailRank_118_60)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 2)
  | 0, _ => rank_eq_118_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1130400, 242521500, 86580140, 61657382700)
  | 1 => (219351, 28355932, 9258931, 4384695964)
  | _ => (1130400, 242521500, 86580140, 61657382700)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 10) (b.u - 2)
  | 0, _ => groupStats_372_118_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_227_65_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 12 10 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 10 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 245, 3, 1683613, 3355714, 32039288071, 31451977238, 0⟩, ⟨1, 179, 1, 3355715, 5601749, 208943818455, 208845822975, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_78_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_78_41)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_78_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_78_41)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_78_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (372800, 57570800, 18898620, 10626650800)
  | 1 => (218229, 28101238, 9210498, 4326880426)
  | _ => (372800, 57570800, 18898620, 10626650800)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 10) (b.u - 2)
  | 0, _ => groupStats_271_78_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_226_65_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 13 10 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 10 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 248, 3, 1814684, 3512318, 20645941721, 20060892467, 0⟩, ⟨1, 179, 1, 3512319, 5601749, 199286219925, 199190006181, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_78_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_78_41)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_78_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_78_41)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_78_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (371200, 57137200, 18815680, 10509145200)
  | 1 => (217107, 27847666, 9162065, 4269573154)
  | _ => (371200, 57137200, 18815680, 10509145200)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 10) (b.u - 2)
  | 0, _ => groupStats_270_78_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_225_65_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 14 10 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 10 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 250, 3, 1945755, 3644332, 6885021389, 6302703678, 0⟩, ⟨1, 217, 2, 3644333, 5601749, 23394791610, 23229758313, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_78_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_78_41)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_78_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_78_41)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_78_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (369600, 56705200, 18732740, 10392505200)
  | 1 => (215985, 27595216, 9113632, 4212771904)
  | _ => (369600, 56705200, 18732740, 10392505200)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 10) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_269_78_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_224_65_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 15 10 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 10 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 241009⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 259, 3, 2076826, 3461858, 102973421501, 102280468430, 0⟩, ⟨1, 207, 2, 3461859, 5601749, 22450814877, 22295135694, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_83_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_83_41)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_83_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_83_41)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_83_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (439761, 71299375, 23716693, 13798746913)
  | 1 => (214863, 27343888, 9065199, 4156474432)
  | _ => (439761, 71299375, 23716693, 13798746913)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 10) (b.u - 2)
  | 0, _ => groupStats_284_83_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_223_65_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 16 10 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 16 10 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 264, 3, 2207897, 3723185, 82654212771, 81963780552, 0⟩, ⟨1, 212, 2, 3723186, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_83_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_83_41)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_83_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_83_41)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_83_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (437955, 70786471, 23617062, 13653082177)
  | 1 => (213741, 27093682, 9016766, 4100678494)
  | _ => (437955, 70786471, 23617062, 13653082177)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 10) (b.u - 2)
  | 0, _ => groupStats_283_83_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_222_65_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 17 10 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 10 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 31892⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨360, 122, 59, 4100000, 31892⟩
private def bonds : List AQInterval := [⟨0, 323, 4, 2338968, 3904386, 199191205074, 197903531604, 0⟩, ⟨1, 214, 2, 3904387, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_112_57, tailRank_112_57)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_32)
  | _ => (baseRank_112_57, tailRank_112_57)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 2)
  | 0, _ => rank_eq_112_57.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (932463, 184680741, 67712428, 43229280339)
  | 1 => (212619, 26844598, 8968333, 4045381846)
  | _ => (932463, 184680741, 67712428, 43229280339)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 10) (b.u - 2)
  | 0, _ => groupStats_342_112_57.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_221_65_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 18 10 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 18 10 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 71156⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨360, 122, 59, 4100000, 71156⟩
private def bonds : List AQInterval := [⟨0, 326, 4, 2470039, 4063773, 156082392000, 154237902210, 0⟩, ⟨1, 212, 2, 4063774, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_112_57, tailRank_112_57)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_32)
  | _ => (baseRank_112_57, tailRank_112_57)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 2)
  | 0, _ => rank_eq_112_57.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (929214, 183569583, 67470368, 42849264303)
  | 1 => (211497, 26596636, 8919900, 3990582244)
  | _ => (929214, 183569583, 67470368, 42849264303)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 10) (b.u - 2)
  | 0, _ => groupStats_341_112_57.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_220_65_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 19 10 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 19 10 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 47573⟩
  | 1 => ⟨239, 75, 34, 3200000, 241076⟩
  | _ => ⟨384, 128, 62, 4200000, 47573⟩
private def bonds : List AQInterval := [⟨0, 342, 4, 2601110, 4199482, 320989682788, 319483608105, 0⟩, ⟨1, 212, 2, 4199483, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_118_60, tailRank_118_60)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_32)
  | _ => (baseRank_118_60, tailRank_118_60)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 2)
  | 0, _ => rank_eq_118_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1101600, 231908700, 84319260, 57746414700)
  | 1 => (210375, 26349796, 8871467, 3936277444)
  | _ => (1101600, 231908700, 84319260, 57746414700)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 10) (b.u - 2)
  | 0, _ => groupStats_364_118_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_219_65_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 20 10 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 10 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 31901⟩
  | 1 => ⟨239, 75, 34, 3200000, 241099⟩
  | _ => ⟨384, 128, 62, 4200000, 31901⟩
private def bonds : List AQInterval := [⟨0, 339, 4, 2732181, 4299025, 210693597801, 209243608896, 0⟩, ⟨1, 212, 2, 4299026, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_118_60, tailRank_118_60)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_32)
  | _ => (baseRank_118_60, tailRank_118_60)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 2)
  | 0, _ => rank_eq_118_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1098000, 230598300, 84036650, 57269429100)
  | 1 => (209253, 26104078, 8823034, 3882465202)
  | _ => (1098000, 230598300, 84036650, 57269429100)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 10) (b.u - 2)
  | 0, _ => groupStats_363_118_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_218_65_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 21 10 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 10 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 71133⟩
  | 1 => ⟨239, 75, 34, 3200000, 241084⟩
  | _ => ⟨384, 128, 62, 4200000, 71133⟩
private def bonds : List AQInterval := [⟨0, 343, 4, 2863252, 4322281, 219385780236, 217213396236, 0⟩, ⟨1, 213, 2, 4322282, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_118_60, tailRank_118_60)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_32)
  | _ => (baseRank_118_60, tailRank_118_60)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 2)
  | 0, _ => rank_eq_118_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1094400, 229291500, 83754040, 56795060700)
  | 1 => (208131, 25859482, 8774601, 3829143274)
  | _ => (1094400, 229291500, 83754040, 56795060700)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 10) (b.u - 2)
  | 0, _ => groupStats_362_118_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_217_65_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 22 10 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 10 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 71139⟩
  | 1 => ⟨239, 75, 34, 3200000, 240999⟩
  | _ => ⟨384, 128, 62, 4200000, 71139⟩
private def bonds : List AQInterval := [⟨0, 345, 4, 2994323, 4041629, 143552364770, 141620542236, 0⟩, ⟨1, 214, 2, 4041630, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_118_60, tailRank_118_60)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_32)
  | _ => (baseRank_118_60, tailRank_118_60)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 2)
  | 0, _ => rank_eq_118_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1090800, 227988300, 83471430, 56323302300)
  | 1 => (207009, 25616008, 8726168, 3776309416)
  | _ => (1090800, 227988300, 83471430, 56323302300)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 10) (b.u - 2)
  | 0, _ => groupStats_361_118_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_216_65_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 23 10 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 10 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 106453⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 128, 62, 4200000, 106453⟩
private def bonds : List AQInterval := [⟨0, 348, 4, 3125394, 4664048, 63126581270, 61683978153, 0⟩, ⟨1, 216, 2, 4664049, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_118_60, tailRank_118_60)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_32)
  | _ => (baseRank_118_60, tailRank_118_60)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 2)
  | 0, _ => rank_eq_118_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1087200, 226688700, 83188820, 55854146700)
  | 1 => (205887, 25373656, 8677735, 3723961384)
  | _ => (1087200, 226688700, 83188820, 55854146700)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 10) (b.u - 2)
  | 0, _ => groupStats_360_118_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_215_65_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 24 10 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 10 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 71132⟩
  | 1 => ⟨239, 75, 34, 3200000, 241122⟩
  | _ => ⟨384, 128, 62, 4200000, 71132⟩
private def bonds : List AQInterval := [⟨0, 352, 4, 3256465, 4758090, 0, 0, 0⟩, ⟨1, 216, 2, 4758091, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_118_60, tailRank_118_60)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_32)
  | _ => (baseRank_118_60, tailRank_118_60)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 2)
  | 0, _ => rank_eq_118_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1083600, 225392700, 82906210, 55387586700)
  | 1 => (204765, 25132426, 8629302, 3672096934)
  | _ => (1083600, 225392700, 82906210, 55387586700)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 10) (b.u - 2)
  | 0, _ => groupStats_359_118_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_214_65_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 25 10 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 10 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p25

namespace p26
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 241073⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 289, 3, 3387536, 4635689, 0, 0, 0⟩, ⟨1, 217, 2, 4635690, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_90_45, Koala7000.Anchor25QCert.UpperLow7040.tailRank_90_45)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_90_45, Koala7000.Anchor25QCert.UpperLow7040.tailRank_90_45)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_90_45.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (497260, 80183175, 29008635, 15305289855)
  | 1 => (203643, 24892318, 8580869, 3620713822)
  | _ => (497260, 80183175, 29008635, 15305289855)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 26) (b.w - 10) (b.u - 2)
  | 0, _ => groupStats_279_90_45.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_213_65_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 26 10 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 26 10 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p26

namespace p27
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 215, 2, 3518607, 4105427, 33461991610, 33295709351, 0⟩, ⟨1, 223, 2, 4105428, 5601749, 4498785870, 4333818078, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_32)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_32)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (202521, 24653332, 8532436, 3569809804)
  | 1 => (202521, 24653332, 8532436, 3569809804)
  | _ => (202521, 24653332, 8532436, 3569809804)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 27) (b.w - 10) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_212_65_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_212_65_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 27 10 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 27 10 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p27

namespace p28
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 2329⟩
  | _ => ⟨239, 75, 34, 3200000, 2329⟩
private def bonds : List AQInterval := [⟨0, 218, 2, 3649678, 5601749, 24050788735, 23884532678, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_32)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (201399, 24415468, 8484003, 3519382636)
  | _ => (201399, 24415468, 8484003, 3519382636)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 28) (b.w - 10) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_211_65_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 28 10 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 28 10 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p28

namespace p29
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 2329⟩
  | _ => ⟨239, 75, 34, 3200000, 2329⟩
private def bonds : List AQInterval := [⟨0, 220, 2, 3780749, 5601749, 13279588735, 13114668980, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_32)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (200277, 24178726, 8435570, 3469430074)
  | _ => (200277, 24178726, 8435570, 3469430074)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 29) (b.w - 10) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_210_65_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 29 10 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 29 10 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p29

namespace p30
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 2329⟩
  | _ => ⟨239, 75, 34, 3200000, 2329⟩
private def bonds : List AQInterval := [⟨0, 221, 2, 3911820, 5601749, 6767404650, 6530211045, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_32)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (199155, 23943106, 8387137, 3419949874)
  | _ => (199155, 23943106, 8387137, 3419949874)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 30) (b.w - 10) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_209_65_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 30 10 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 30 10 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p30

namespace p31
private def book : Nat → BankSpec
  | 0 => ⟨255, 74, 34, 3200000, 2329⟩
  | _ => ⟨255, 74, 34, 3200000, 2329⟩
private def bonds : List AQInterval := [⟨0, 233, 2, 4042891, 5601749, 6402571470, 6152250663, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_74_34, Koala7000.Anchor25QCert.RegularTail7040.tailRank_74_34)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_74_34, Koala7000.Anchor25QCert.RegularTail7040.tailRank_74_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_74_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (314265, 45709055, 15059380, 7942209835)
  | _ => (314265, 45709055, 15059380, 7942209835)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_255_74_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_32, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_32)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_32, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_32)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (210177, 26803920, 8736112, 4089709008)
  | _ => (210177, 26803920, 8736112, 4089709008)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 31) (b.w - 10) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_224_64_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 31 10 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 31 10 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨223, 83, 38, 3200000, 2306⟩
  | _ => ⟨223, 83, 38, 3200000, 2306⟩
private def bonds : List AQInterval := [⟨0, 214, 2, 4173962, 5601749, 2034750477, 1856037354, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_83_38, Koala7000.Anchor25QCert.HighRoute7040.tailRank_83_38)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_83_38, Koala7000.Anchor25QCert.HighRoute7040.tailRank_83_38)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_83_38.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (327405, 43027595, 17461470, 6612745295)
  | _ => (327405, 43027595, 17461470, 6612745295)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_223_83_38.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_36, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_36)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_36, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_36)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_36.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (218633, 24704826, 10274345, 3257581084)
  | _ => (218633, 24704826, 10274345, 3257581084)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 32) (b.w - 10) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_191_73_36.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 32 10 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 32 10 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p32

namespace p33
private def book : Nat → BankSpec
  | 0 => ⟨223, 83, 38, 3200000, 2306⟩
  | 1 => ⟨360, 122, 59, 4100000, 2353⟩
  | _ => ⟨223, 83, 38, 3200000, 2306⟩
private def bonds : List AQInterval := [⟨0, 214, 2, 4305033, 4435684, 0, 0, 0⟩, ⟨1, 322, 3, 4435685, 5601749, 51724812025, 50347771214, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_83_38, Koala7000.Anchor25QCert.HighRoute7040.tailRank_83_38)
  | 1 => (baseRank_122_59, tailRank_122_59)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_83_38, Koala7000.Anchor25QCert.HighRoute7040.tailRank_83_38)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_83_38.symm
  | 1, _ => rank_eq_122_59.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (327405, 43027595, 17461470, 6612745295)
  | 1 => (1152000, 241264960, 90996920, 59536356160)
  | _ => (327405, 43027595, 17461470, 6612745295)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_223_83_38.symm
  | 1, _ => groupStats_360_122_59.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_36, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_36)
  | 1 => (baseRank_112_57, tailRank_112_57)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_36, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_36)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_36.symm
  | 1, _ => rank_eq_112_57.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (217227, 24436280, 10206154, 3206288798)
  | 1 => (883728, 168354516, 64081528, 37759085244)
  | _ => (217227, 24436280, 10206154, 3206288798)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 33) (b.w - 10) (b.u - 2)
  | 0, _ => groupStats_190_73_36.symm
  | 1, _ => groupStats_327_112_57.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 33 10 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 33 10 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p33

namespace p34
private def book : Nat → BankSpec
  | 0 => ⟨267, 84, 38, 3200000, 2351⟩
  | _ => ⟨267, 84, 38, 3200000, 2351⟩
private def bonds : List AQInterval := [⟨0, 241, 2, 4436104, 5601749, 49045848393, 48820775595, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_84_38, Koala7000.Anchor25QCert.RegularTail7040.tailRank_84_38)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_84_38, Koala7000.Anchor25QCert.RegularTail7040.tailRank_84_38)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_84_38.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (414258, 63718135, 22467406, 11627995379)
  | _ => (414258, 63718135, 22467406, 11627995379)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_267_84_38.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.TailLow7040.baseRank_74_36, Koala7000.Anchor25QCert.TailLow7040.tailRank_74_36)
  | _ => (Koala7000.Anchor25QCert.TailLow7040.baseRank_74_36, Koala7000.Anchor25QCert.TailLow7040.tailRank_74_36)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.TailLow7040.rank_eq_74_36.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (284271, 38202944, 13625731, 6087495596)
  | _ => (284271, 38202944, 13625731, 6087495596)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 34) (b.w - 10) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_233_74_36.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 34 10 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 34 10 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p34

namespace p35
private def book : Nat → BankSpec
  | 0 => ⟨267, 84, 38, 3200000, 2351⟩
  | _ => ⟨267, 84, 38, 3200000, 2351⟩
private def bonds : List AQInterval := [⟨0, 241, 2, 4567175, 5601749, 31017055665, 30797106549, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_84_38, Koala7000.Anchor25QCert.RegularTail7040.tailRank_84_38)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_84_38, Koala7000.Anchor25QCert.RegularTail7040.tailRank_84_38)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_84_38.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (414258, 63718135, 22467406, 11627995379)
  | _ => (414258, 63718135, 22467406, 11627995379)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_267_84_38.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.TailLow7040.baseRank_74_36, Koala7000.Anchor25QCert.TailLow7040.tailRank_74_36)
  | _ => (Koala7000.Anchor25QCert.TailLow7040.baseRank_74_36, Koala7000.Anchor25QCert.TailLow7040.tailRank_74_36)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.TailLow7040.rank_eq_74_36.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (282828, 37866725, 13554802, 6009156569)
  | _ => (282828, 37866725, 13554802, 6009156569)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 35) (b.w - 10) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_232_74_36.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 35 10 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 35 10 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p35

namespace p36
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 47677⟩
  | _ => ⟨360, 122, 59, 4100000, 47677⟩
private def bonds : List AQInterval := [⟨0, 330, 3, 4698246, 5601749, 3819011655, 2949868686, 0⟩]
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
  | 0 => (baseRank_112_57, tailRank_112_57)
  | _ => (baseRank_112_57, tailRank_112_57)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 2)
  | 0, _ => rank_eq_112_57.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (873981, 165176994, 63355348, 36723206574)
  | _ => (873981, 165176994, 63355348, 36723206574)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 36) (b.w - 10) (b.u - 2)
  | 0, _ => groupStats_324_112_57.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 36 10 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 36 10 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p36

namespace p37
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 47678⟩
  | _ => ⟨360, 122, 59, 4100000, 47678⟩
private def bonds : List AQInterval := [⟨0, 332, 3, 4829317, 5601749, 14991488840, 14112206491, 0⟩]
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
  | 0 => (baseRank_112_57, tailRank_112_57)
  | _ => (baseRank_112_57, tailRank_112_57)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 2)
  | 0, _ => rank_eq_112_57.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (870732, 164124318, 63113288, 36382139550)
  | _ => (870732, 164124318, 63113288, 36382139550)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 37) (b.w - 10) (b.u - 2)
  | 0, _ => groupStats_323_112_57.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 37 10 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 37 10 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p37

namespace p38
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 3243⟩
  | _ => ⟨360, 122, 59, 4100000, 3243⟩
private def bonds : List AQInterval := [⟨0, 332, 3, 4960388, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_112_57, tailRank_112_57)
  | _ => (baseRank_112_57, tailRank_112_57)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 2)
  | 0, _ => rank_eq_112_57.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (867483, 163074891, 62871228, 36043174629)
  | _ => (867483, 163074891, 62871228, 36043174629)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 38) (b.w - 10) (b.u - 2)
  | 0, _ => groupStats_322_112_57.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 38 10 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 38 10 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p38

namespace p39
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 31947⟩
  | _ => ⟨360, 122, 59, 4100000, 31947⟩
private def bonds : List AQInterval := [⟨0, 336, 3, 5091459, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_112_57, tailRank_112_57)
  | _ => (baseRank_112_57, tailRank_112_57)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 2)
  | 0, _ => rank_eq_112_57.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (864234, 162028713, 62629168, 35706305313)
  | _ => (864234, 162028713, 62629168, 35706305313)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 39) (b.w - 10) (b.u - 2)
  | 0, _ => groupStats_321_112_57.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 39 10 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 39 10 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p39

namespace p40
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 14479⟩
  | _ => ⟨384, 128, 62, 4200000, 14479⟩
private def bonds : List AQInterval := [⟨0, 351, 3, 5222530, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_118_60, tailRank_118_60)
  | _ => (baseRank_118_60, tailRank_118_60)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 2)
  | 0, _ => rank_eq_118_60.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1029600, 206384700, 78667060, 48695762700)
  | _ => (1029600, 206384700, 78667060, 48695762700)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 40) (b.w - 10) (b.u - 2)
  | 0, _ => groupStats_344_118_60.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 40 10 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 40 10 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p40

namespace p41
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 1500⟩
  | _ => ⟨360, 122, 59, 4100000, 1500⟩
private def bonds : List AQInterval := [⟨0, 345, 3, 5353601, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_112_57, tailRank_112_57)
  | _ => (baseRank_112_57, tailRank_112_57)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 2)
  | 0, _ => rank_eq_112_57.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (857736, 159946104, 62145048, 35038827504)
  | _ => (857736, 159946104, 62145048, 35038827504)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 41) (b.w - 10) (b.u - 2)
  | 0, _ => groupStats_319_112_57.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 41 10 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 41 10 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p41

theorem choose (d : Nat) (hd : 10 - 2 ≤ d) (hdHi : d ≤ 41)
    (hLive : lamStartExact d 10 2601 2900 ≤ 5601749) (hReg : Regular d 10 2) : HasBook d 10 2 := by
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
  | _ + 42 => omega

end R10H2

end Koala7000.Anchor25QCert.W11Regular7040

end BundlePiece1

section BundlePiece2

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.W11Regular7040

namespace R10H3

namespace p7
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 241088⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 196, 3, 897187, 2057917, 15215963484, 14859544718, 0⟩, ⟨1, 199, 3, 2057918, 3863971, 0, 0, 0⟩, ⟨0, 218, 2, 3863972, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_31)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_31)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (224560, 29593200, 9475232, 4673119360)
  | 1 => (224560, 29593200, 9475232, 4673119360)
  | _ => (224560, 29593200, 9475232, 4673119360)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 7) (b.w - 10) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_232_65_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_232_65_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 7 10 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 7 10 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p7

namespace p8
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 107236⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 204, 3, 1028258, 1786313, 2351106975, 1996284255, 0⟩, ⟨1, 204, 3, 1786314, 3314830, 0, 0, 0⟩, ⟨0, 219, 2, 3314831, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_31)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_31)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (223440, 29333360, 9426928, 4612836480)
  | 1 => (223440, 29333360, 9426928, 4612836480)
  | _ => (223440, 29333360, 9426928, 4612836480)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 8) (b.w - 10) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_231_65_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_231_65_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 8 10 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 8 10 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p8

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 47561⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 128, 62, 4200000, 47561⟩
private def bonds : List AQInterval := [⟨0, 319, 5, 1159329, 2499563, 304472225295, 301753886895, 0⟩, ⟨1, 195, 2, 2499564, 4440172, 30309776789, 30069662458, 0⟩, ⟨1, 223, 2, 4440173, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_118_59, tailRank_118_59)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_31)
  | _ => (baseRank_118_59, tailRank_118_59)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 3)
  | 0, _ => rank_eq_118_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1141200, 246560700, 87427970, 63168050700)
  | 1 => (222320, 29074640, 9378624, 4553072160)
  | _ => (1141200, 246560700, 87427970, 63168050700)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 10) (b.u - 3)
  | 0, _ => groupStats_375_118_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_230_65_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 9 10 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 9 10 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 71085⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 128, 62, 4200000, 71085⟩
private def bonds : List AQInterval := [⟨0, 323, 5, 1290400, 2508298, 213752225295, 211042462095, 0⟩, ⟨1, 201, 2, 2508299, 4285288, 79593203193, 79425796233, 0⟩, ⟨1, 222, 2, 4285289, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_118_59, tailRank_118_59)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_31)
  | _ => (baseRank_118_59, tailRank_118_59)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 3)
  | 0, _ => rank_eq_118_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1137600, 245210700, 87145360, 62661800700)
  | 1 => (221200, 28817040, 9330320, 4493824160)
  | _ => (1137600, 245210700, 87145360, 62661800700)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 10) (b.u - 3)
  | 0, _ => groupStats_374_118_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_229_65_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 10 10 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 10 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 1500⟩
  | 1 => ⟨384, 128, 62, 4200000, 71247⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 128, 62, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 326, 5, 1421471, 2084211, 119340539747, 116639700699, 0⟩, ⟨1, 307, 4, 2084212, 3153704, 434579065472, 433214179472, 0⟩, ⟨2, 176, 1, 3153705, 5601749, 209775821395, 209678889875, 0⟩]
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
  | 0 => (baseRank_118_59, tailRank_118_59)
  | 1 => (baseRank_118_59, tailRank_118_59)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_31)
  | _ => (baseRank_118_59, tailRank_118_59)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 3)
  | 0, _ => rank_eq_118_59.symm
  | 1, _ => rank_eq_118_59.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1134000, 243864300, 86862750, 62158247100)
  | 1 => (1134000, 243864300, 86862750, 62158247100)
  | 2 => (220080, 28560560, 9282016, 4435090240)
  | _ => (1134000, 243864300, 86862750, 62158247100)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 10) (b.u - 3)
  | 0, _ => groupStats_373_118_59.symm
  | 1, _ => groupStats_373_118_59.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_228_65_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 11 10 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 10 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 6711⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨384, 128, 62, 4200000, 6711⟩
private def bonds : List AQInterval := [⟨0, 321, 5, 1552542, 3169593, 32312225295, 29619612495, 0⟩, ⟨1, 179, 1, 3169594, 5601749, 217167816985, 217068217625, 0⟩]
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
  | 0 => (baseRank_118_59, tailRank_118_59)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_31)
  | _ => (baseRank_118_59, tailRank_118_59)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 3)
  | 0, _ => rank_eq_118_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1130400, 242521500, 86580140, 61657382700)
  | 1 => (218960, 28305200, 9233712, 4376868160)
  | _ => (1130400, 242521500, 86580140, 61657382700)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 10) (b.u - 3)
  | 0, _ => groupStats_372_118_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_227_65_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 12 10 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 10 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 245, 3, 1683613, 3355714, 32039288071, 31451977238, 0⟩, ⟨1, 179, 1, 3355715, 5601749, 207535818455, 207437997655, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_78_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_78_40)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_78_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_78_40)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_78_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (372800, 57570800, 18898620, 10626650800)
  | 1 => (217840, 28050960, 9185408, 4319155680)
  | _ => (372800, 57570800, 18898620, 10626650800)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 10) (b.u - 3)
  | 0, _ => groupStats_271_78_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_226_65_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 13 10 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 10 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 248, 3, 1814684, 3512318, 20645941721, 20060892467, 0⟩, ⟨1, 179, 1, 3512319, 5601749, 197903819925, 197807777685, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_78_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_78_40)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_78_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_78_40)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_78_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (371200, 57137200, 18815680, 10509145200)
  | 1 => (216720, 27797840, 9137104, 4261950560)
  | _ => (371200, 57137200, 18815680, 10509145200)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 10) (b.u - 3)
  | 0, _ => groupStats_270_78_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_225_65_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 14 10 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 10 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 250, 3, 1945755, 3644332, 6885021389, 6302703678, 0⟩, ⟨1, 217, 2, 3644333, 5601749, 21023591610, 20858852490, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_78_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_78_40)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_78_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_78_40)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_78_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (369600, 56705200, 18732740, 10392505200)
  | 1 => (215600, 27545840, 9088800, 4205250560)
  | _ => (369600, 56705200, 18732740, 10392505200)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 10) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_269_78_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_224_65_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 15 10 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 10 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 240980⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 261, 3, 2076826, 3510953, 105965139594, 105271815363, 0⟩, ⟨1, 209, 2, 3510954, 5601749, 22991609025, 22833539505, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_83_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_83_40)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_83_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_83_40)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_83_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (439274, 71220116, 23676516, 13783441254)
  | 1 => (214480, 27294960, 9040496, 4149053440)
  | _ => (439274, 71220116, 23676516, 13783441254)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 10) (b.u - 3)
  | 0, _ => groupStats_284_83_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_223_65_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 16 10 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 16 10 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 265, 3, 2207897, 3740878, 81917986854, 81227645973, 0⟩, ⟨1, 213, 2, 3740879, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_83_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_83_40)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_83_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_83_40)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_83_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (437470, 70707780, 23577050, 13637937830)
  | 1 => (213360, 27045200, 8992192, 4093356960)
  | _ => (437470, 70707780, 23577050, 13637937830)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 10) (b.u - 3)
  | 0, _ => groupStats_283_83_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_222_65_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 17 10 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 10 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 31889⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨360, 122, 59, 4100000, 31889⟩
private def bonds : List AQInterval := [⟨0, 324, 4, 2338968, 3918277, 203209190440, 201915318212, 0⟩, ⟨1, 213, 2, 3918278, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_112_56, tailRank_112_56)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_31)
  | _ => (baseRank_112_56, tailRank_112_56)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 3)
  | 0, _ => rank_eq_112_56.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (932463, 184680741, 67712428, 43229280339)
  | 1 => (212240, 26796560, 8943888, 4038158880)
  | _ => (932463, 184680741, 67712428, 43229280339)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 10) (b.u - 3)
  | 0, _ => groupStats_342_112_56.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_221_65_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 18 10 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 18 10 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 71156⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨360, 122, 59, 4100000, 71156⟩
private def bonds : List AQInterval := [⟨0, 326, 4, 2470039, 4069026, 156082392000, 154237902210, 0⟩, ⟨1, 212, 2, 4069027, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_112_56, tailRank_112_56)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_31)
  | _ => (baseRank_112_56, tailRank_112_56)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 3)
  | 0, _ => rank_eq_112_56.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (929214, 183569583, 67470368, 42849264303)
  | 1 => (211120, 26549040, 8895584, 3983456960)
  | _ => (929214, 183569583, 67470368, 42849264303)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 10) (b.u - 3)
  | 0, _ => groupStats_341_112_56.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_220_65_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 19 10 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 19 10 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 6711⟩
  | 1 => ⟨239, 75, 34, 3200000, 241076⟩
  | _ => ⟨384, 128, 62, 4200000, 6711⟩
private def bonds : List AQInterval := [⟨0, 337, 4, 2601110, 4200536, 296226564770, 294755377653, 0⟩, ⟨1, 212, 2, 4200537, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_118_59, tailRank_118_59)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_31)
  | _ => (baseRank_118_59, tailRank_118_59)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 3)
  | 0, _ => rank_eq_118_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1101600, 231908700, 84319260, 57746414700)
  | 1 => (210000, 26302640, 8847280, 3929248960)
  | _ => (1101600, 231908700, 84319260, 57746414700)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 10) (b.u - 3)
  | 0, _ => groupStats_364_118_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_219_65_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 20 10 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 10 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 47593⟩
  | 1 => ⟨239, 75, 34, 3200000, 241098⟩
  | _ => ⟨384, 128, 62, 4200000, 47593⟩
private def bonds : List AQInterval := [⟨0, 340, 4, 2732181, 4294868, 215662181270, 214205159907, 0⟩, ⟨1, 212, 2, 4294869, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_118_59, tailRank_118_59)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_31)
  | _ => (baseRank_118_59, tailRank_118_59)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 3)
  | 0, _ => rank_eq_118_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1098000, 230598300, 84036650, 57269429100)
  | 1 => (208880, 26057360, 8798976, 3875532640)
  | _ => (1098000, 230598300, 84036650, 57269429100)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 10) (b.u - 3)
  | 0, _ => groupStats_363_118_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_218_65_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 21 10 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 10 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 71133⟩
  | 1 => ⟨239, 75, 34, 3200000, 241065⟩
  | _ => ⟨384, 128, 62, 4200000, 71133⟩
private def bonds : List AQInterval := [⟨0, 343, 4, 2863252, 4242978, 219385780236, 217213396236, 0⟩, ⟨1, 213, 2, 4242979, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_118_59, tailRank_118_59)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_31)
  | _ => (baseRank_118_59, tailRank_118_59)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 3)
  | 0, _ => rank_eq_118_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1094400, 229291500, 83754040, 56795060700)
  | 1 => (207760, 25813200, 8750672, 3822305760)
  | _ => (1094400, 229291500, 83754040, 56795060700)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 10) (b.u - 3)
  | 0, _ => groupStats_362_118_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_217_65_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 22 10 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 10 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 47608⟩
  | 1 => ⟨239, 75, 34, 3200000, 241080⟩
  | _ => ⟨384, 128, 62, 4200000, 47608⟩
private def bonds : List AQInterval := [⟨0, 342, 4, 2994323, 3859164, 129049814362, 127614117457, 0⟩, ⟨1, 208, 2, 3859165, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_118_59, tailRank_118_59)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_31)
  | _ => (baseRank_118_59, tailRank_118_59)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 3)
  | 0, _ => rank_eq_118_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1090800, 227988300, 83471430, 56323302300)
  | 1 => (206640, 25570160, 8702368, 3769566080)
  | _ => (1090800, 227988300, 83471430, 56323302300)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 10) (b.u - 3)
  | 0, _ => groupStats_361_118_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_216_65_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 23 10 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 10 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 106453⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 128, 62, 4200000, 106453⟩
private def bonds : List AQInterval := [⟨0, 348, 4, 3125394, 4663578, 63126581270, 61683978153, 0⟩, ⟨1, 216, 2, 4663579, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_118_59, tailRank_118_59)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_31)
  | _ => (baseRank_118_59, tailRank_118_59)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 3)
  | 0, _ => rank_eq_118_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1087200, 226688700, 83188820, 55854146700)
  | 1 => (205520, 25328240, 8654064, 3717311360)
  | _ => (1087200, 226688700, 83188820, 55854146700)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 10) (b.u - 3)
  | 0, _ => groupStats_360_118_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_215_65_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 24 10 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 10 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 106434⟩
  | 1 => ⟨239, 75, 34, 3200000, 241119⟩
  | _ => ⟨384, 128, 62, 4200000, 106434⟩
private def bonds : List AQInterval := [⟨0, 353, 4, 3256465, 4746001, 0, 0, 0⟩, ⟨1, 216, 2, 4746002, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_118_59, tailRank_118_59)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_31)
  | _ => (baseRank_118_59, tailRank_118_59)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 3)
  | 0, _ => rank_eq_118_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1083600, 225392700, 82906210, 55387586700)
  | 1 => (204400, 25087440, 8605760, 3665539360)
  | _ => (1083600, 225392700, 82906210, 55387586700)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 10) (b.u - 3)
  | 0, _ => groupStats_359_118_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_214_65_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 25 10 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 10 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p25

namespace p26
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 241062⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 288, 3, 3387536, 4587808, 0, 0, 0⟩, ⟨1, 217, 2, 4587809, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_90_44, Koala7000.Anchor25QCert.UpperLow7040.tailRank_90_44)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_90_44, Koala7000.Anchor25QCert.UpperLow7040.tailRank_90_44)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_90_44.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (497025, 80145105, 28987485, 15298041045)
  | 1 => (203280, 24847760, 8557456, 3614247840)
  | _ => (497025, 80145105, 28987485, 15298041045)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 26) (b.w - 10) (b.u - 3)
  | 0, _ => groupStats_279_90_44.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_213_65_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 26 10 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 26 10 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p26

namespace p27
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 215, 2, 3518607, 4045795, 31071591610, 30905605910, 0⟩, ⟨1, 221, 2, 4045796, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_31)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_31)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (202160, 24609200, 8509152, 3563434560)
  | 1 => (202160, 24609200, 8509152, 3563434560)
  | _ => (202160, 24609200, 8509152, 3563434560)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 27) (b.w - 10) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_212_65_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_212_65_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 27 10 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 27 10 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p27

namespace p28
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 2329⟩
  | _ => ⟨239, 75, 34, 3200000, 2329⟩
private def bonds : List AQInterval := [⟨0, 218, 2, 3649678, 5601749, 21660388735, 21494429237, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_31)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_31.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (201040, 24371760, 8460848, 3513097280)
  | _ => (201040, 24371760, 8460848, 3513097280)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 28) (b.w - 10) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_211_65_31.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 28 10 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 28 10 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p28

namespace p29
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 2329⟩
  | _ => ⟨239, 75, 34, 3200000, 2329⟩
private def bonds : List AQInterval := [⟨0, 220, 2, 3780749, 5601749, 10908388735, 10743763157, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_31)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_31.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (199920, 24135440, 8412544, 3463233760)
  | _ => (199920, 24135440, 8412544, 3463233760)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 29) (b.w - 10) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_210_65_31.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 29 10 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 29 10 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p29

namespace p30
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 2329⟩
  | _ => ⟨239, 75, 34, 3200000, 2329⟩
private def bonds : List AQInterval := [⟨0, 221, 2, 3911820, 5601749, 3359404650, 3122633850, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_31)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_31.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (198800, 23900240, 8364240, 3413841760)
  | _ => (198800, 23900240, 8364240, 3413841760)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 30) (b.w - 10) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_209_65_31.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 30 10 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 30 10 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p30

namespace p31
private def book : Nat → BankSpec
  | 0 => ⟨255, 74, 34, 3200000, 2329⟩
  | _ => ⟨255, 74, 34, 3200000, 2329⟩
private def bonds : List AQInterval := [⟨0, 233, 2, 4042891, 5601749, 4549771470, 4299680526, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_74_34, Koala7000.Anchor25QCert.RegularTail7040.tailRank_74_34)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_74_34, Koala7000.Anchor25QCert.RegularTail7040.tailRank_74_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_74_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (314265, 45709055, 15059380, 7942209835)
  | _ => (314265, 45709055, 15059380, 7942209835)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_255_74_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_31)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_31)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_31.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (209984, 26779216, 8723760, 4085947824)
  | _ => (209984, 26779216, 8723760, 4085947824)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 31) (b.w - 10) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_224_64_31.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 31 10 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 31 10 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨223, 83, 38, 3200000, 2306⟩
  | _ => ⟨223, 83, 38, 3200000, 2306⟩
private def bonds : List AQInterval := [⟨0, 214, 2, 4173962, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_83_38, Koala7000.Anchor25QCert.HighRoute7040.tailRank_83_38)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_83_38, Koala7000.Anchor25QCert.HighRoute7040.tailRank_83_38)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_83_38.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (327405, 43027595, 17461470, 6612745295)
  | _ => (327405, 43027595, 17461470, 6612745295)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_223_83_38.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_73_35, Koala7000.Anchor25QCert.RegularTail7040.tailRank_73_35)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_73_35, Koala7000.Anchor25QCert.RegularTail7040.tailRank_73_35)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_73_35.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (218322, 24669450, 10251798, 3252930408)
  | _ => (218322, 24669450, 10251798, 3252930408)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 32) (b.w - 10) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_191_73_35.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 32 10 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 32 10 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p32

namespace p33
private def book : Nat → BankSpec
  | 0 => ⟨223, 83, 38, 3200000, 2306⟩
  | 1 => ⟨360, 122, 59, 4100000, 2346⟩
  | _ => ⟨223, 83, 38, 3200000, 2306⟩
private def bonds : List AQInterval := [⟨0, 215, 2, 4305033, 4397806, 0, 0, 0⟩, ⟨1, 323, 3, 4397807, 5601749, 92854550009, 91473526637, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_83_38, Koala7000.Anchor25QCert.HighRoute7040.tailRank_83_38)
  | 1 => (baseRank_122_59, tailRank_122_59)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_83_38, Koala7000.Anchor25QCert.HighRoute7040.tailRank_83_38)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_83_38.symm
  | 1, _ => rank_eq_122_59.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (327405, 43027595, 17461470, 6612745295)
  | 1 => (1152000, 241264960, 90996920, 59536356160)
  | _ => (327405, 43027595, 17461470, 6612745295)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_223_83_38.symm
  | 1, _ => groupStats_360_122_59.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_73_35, Koala7000.Anchor25QCert.RegularTail7040.tailRank_73_35)
  | 1 => (baseRank_112_56, tailRank_112_56)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_73_35, Koala7000.Anchor25QCert.RegularTail7040.tailRank_73_35)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_73_35.symm
  | 1, _ => rank_eq_112_56.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (216918, 24401286, 10183752, 3201711084)
  | 1 => (883728, 168354516, 64081528, 37759085244)
  | _ => (216918, 24401286, 10183752, 3201711084)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 33) (b.w - 10) (b.u - 3)
  | 0, _ => groupStats_190_73_35.symm
  | 1, _ => groupStats_327_112_56.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 33 10 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 33 10 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p33

namespace p34
private def book : Nat → BankSpec
  | 0 => ⟨267, 84, 38, 3200000, 2351⟩
  | _ => ⟨267, 84, 38, 3200000, 2351⟩
private def bonds : List AQInterval := [⟨0, 241, 2, 4436104, 5601749, 45273048393, 45048443658, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_84_38, Koala7000.Anchor25QCert.RegularTail7040.tailRank_84_38)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_84_38, Koala7000.Anchor25QCert.RegularTail7040.tailRank_84_38)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_84_38.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (414258, 63718135, 22467406, 11627995379)
  | _ => (414258, 63718135, 22467406, 11627995379)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_267_84_38.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_74_35, Koala7000.Anchor25QCert.RegularTail7040.tailRank_74_35)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_74_35, Koala7000.Anchor25QCert.RegularTail7040.tailRank_74_35)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_74_35.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (283680, 38123160, 13582590, 6074813400)
  | _ => (283680, 38123160, 13582590, 6074813400)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 34) (b.w - 10) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_233_74_35.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 34 10 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 34 10 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p34

namespace p35
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 9804⟩
  | _ => ⟨360, 122, 59, 4100000, 9804⟩
private def bonds : List AQInterval := [⟨0, 327, 3, 4567175, 5601749, 57102611655, 56228309274, 0⟩]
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
  | 0 => (baseRank_112_56, tailRank_112_56)
  | _ => (baseRank_112_56, tailRank_112_56)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 3)
  | 0, _ => rank_eq_112_56.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (877230, 166232919, 63597408, 37066382199)
  | _ => (877230, 166232919, 63597408, 37066382199)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 35) (b.w - 10) (b.u - 3)
  | 0, _ => groupStats_325_112_56.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 35 10 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 35 10 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p35

namespace p36
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 47677⟩
  | _ => ⟨360, 122, 59, 4100000, 47677⟩
private def bonds : List AQInterval := [⟨0, 330, 3, 4698246, 5601749, 3819011655, 2949868686, 0⟩]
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
  | 0 => (baseRank_112_56, tailRank_112_56)
  | _ => (baseRank_112_56, tailRank_112_56)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 3)
  | 0, _ => rank_eq_112_56.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (873981, 165176994, 63355348, 36723206574)
  | _ => (873981, 165176994, 63355348, 36723206574)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 36) (b.w - 10) (b.u - 3)
  | 0, _ => groupStats_324_112_56.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 36 10 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 36 10 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p36

namespace p37
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 47678⟩
  | _ => ⟨360, 122, 59, 4100000, 47678⟩
private def bonds : List AQInterval := [⟨0, 332, 3, 4829317, 5601749, 14991488840, 14112206491, 0⟩]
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
  | 0 => (baseRank_112_56, tailRank_112_56)
  | _ => (baseRank_112_56, tailRank_112_56)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 3)
  | 0, _ => rank_eq_112_56.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (870732, 164124318, 63113288, 36382139550)
  | _ => (870732, 164124318, 63113288, 36382139550)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 37) (b.w - 10) (b.u - 3)
  | 0, _ => groupStats_323_112_56.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 37 10 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 37 10 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p37

namespace p38
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 3243⟩
  | _ => ⟨360, 122, 59, 4100000, 3243⟩
private def bonds : List AQInterval := [⟨0, 332, 3, 4960388, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_112_56, tailRank_112_56)
  | _ => (baseRank_112_56, tailRank_112_56)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 3)
  | 0, _ => rank_eq_112_56.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (867483, 163074891, 62871228, 36043174629)
  | _ => (867483, 163074891, 62871228, 36043174629)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 38) (b.w - 10) (b.u - 3)
  | 0, _ => groupStats_322_112_56.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 38 10 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 38 10 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p38

namespace p39
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 31947⟩
  | _ => ⟨360, 122, 59, 4100000, 31947⟩
private def bonds : List AQInterval := [⟨0, 336, 3, 5091459, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_112_56, tailRank_112_56)
  | _ => (baseRank_112_56, tailRank_112_56)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 3)
  | 0, _ => rank_eq_112_56.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (864234, 162028713, 62629168, 35706305313)
  | _ => (864234, 162028713, 62629168, 35706305313)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 39) (b.w - 10) (b.u - 3)
  | 0, _ => groupStats_321_112_56.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 39 10 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 39 10 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p39

namespace p40
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 14479⟩
  | _ => ⟨384, 128, 62, 4200000, 14479⟩
private def bonds : List AQInterval := [⟨0, 351, 3, 5222530, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_118_59, tailRank_118_59)
  | _ => (baseRank_118_59, tailRank_118_59)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 3)
  | 0, _ => rank_eq_118_59.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1029600, 206384700, 78667060, 48695762700)
  | _ => (1029600, 206384700, 78667060, 48695762700)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 40) (b.w - 10) (b.u - 3)
  | 0, _ => groupStats_344_118_59.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 40 10 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 40 10 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p40

namespace p41
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 1500⟩
  | _ => ⟨360, 122, 59, 4100000, 1500⟩
private def bonds : List AQInterval := [⟨0, 345, 3, 5353601, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_112_56, tailRank_112_56)
  | _ => (baseRank_112_56, tailRank_112_56)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 3)
  | 0, _ => rank_eq_112_56.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (857736, 159946104, 62145048, 35038827504)
  | _ => (857736, 159946104, 62145048, 35038827504)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 41) (b.w - 10) (b.u - 3)
  | 0, _ => groupStats_319_112_56.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 41 10 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 41 10 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p41

theorem choose (d : Nat) (hd : 10 - 3 ≤ d) (hdHi : d ≤ 41)
    (hLive : lamStartExact d 10 2601 2900 ≤ 5601749) (hReg : Regular d 10 3) : HasBook d 10 3 := by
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

end R10H3

end Koala7000.Anchor25QCert.W11Regular7040

end BundlePiece2

section BundlePiece3

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.W11Regular7040

namespace R10H4

namespace p6
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 241061⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 197, 3, 766116, 2074901, 19242878584, 18885960229, 0⟩, ⟨1, 189, 2, 2074902, 4292586, 98796420744, 98633599134, 0⟩, ⟨0, 217, 2, 4292587, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_30.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (224874, 29747166, 9472360, 4716992364)
  | 1 => (224874, 29747166, 9472360, 4716992364)
  | _ => (224874, 29747166, 9472360, 4716992364)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 6) (b.w - 10) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_233_65_30.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_233_65_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 6 10 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 6 10 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p6

namespace p7
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 241109⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 204, 3, 897187, 1880292, 6421506975, 6066179271, 0⟩, ⟨1, 195, 3, 1880293, 3585151, 0, 0, 0⟩, ⟨0, 218, 2, 3585152, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_30.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (223758, 29487138, 9424310, 4656405840)
  | 1 => (223758, 29487138, 9424310, 4656405840)
  | _ => (223758, 29487138, 9424310, 4656405840)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 7) (b.w - 10) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_232_65_30.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_232_65_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 7 10 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 7 10 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p7

namespace p8
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨384, 128, 62, 4200000, 239196⟩
  | 2 => ⟨239, 75, 34, 3200000, 241006⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 204, 3, 1028258, 1617098, 0, 0, 0⟩, ⟨1, 308, 5, 1617099, 2909728, 0, 0, 0⟩, ⟨2, 201, 2, 2909729, 5601749, 47881214877, 47722380735, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 1 => (baseRank_128_62, tailRank_128_62)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 1, _ => rank_eq_128_62.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (1354941, 302019585, 112370853, 79431072063)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 1, _ => groupStats_384_128_62.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
  | 1 => (baseRank_118_58, tailRank_118_58)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_30.symm
  | 1, _ => rank_eq_118_58.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (222642, 29228226, 9376260, 4596338256)
  | 1 => (1144482, 247845135, 87673056, 63659281153)
  | 2 => (222642, 29228226, 9376260, 4596338256)
  | _ => (222642, 29228226, 9376260, 4596338256)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 8) (b.w - 10) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_231_65_30.symm
  | 1, _ => groupStats_376_118_58.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_231_65_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 8 10 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 8 10 4 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p8

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 47557⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 128, 62, 4200000, 47557⟩
private def bonds : List AQInterval := [⟨0, 320, 5, 1159329, 2502508, 296483825295, 293766241989, 0⟩, ⟨1, 195, 2, 2502509, 4463778, 20286358607, 20047487807, 0⟩, ⟨1, 223, 2, 4463779, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_118_58, tailRank_118_58)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
  | _ => (baseRank_118_58, tailRank_118_58)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => rank_eq_118_58.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1140883, 246491911, 87390564, 63150468929)
  | 1 => (221526, 28970430, 9328210, 4536787380)
  | _ => (1140883, 246491911, 87390564, 63150468929)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 10) (b.u - 4)
  | 0, _ => groupStats_375_118_58.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_230_65_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 9 10 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 9 10 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 71103⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 128, 62, 4200000, 71103⟩
private def bonds : List AQInterval := [⟨0, 320, 5, 1290400, 2380925, 205789025295, 203080014807, 0⟩, ⟨1, 199, 2, 2380926, 4070794, 85487603193, 85319464959, 0⟩, ⟨1, 223, 2, 4070795, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_118_58, tailRank_118_58)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
  | _ => (baseRank_118_58, tailRank_118_58)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => rank_eq_118_58.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1137284, 245142286, 87108072, 62644359554)
  | 1 => (220410, 28713750, 9280160, 4477750980)
  | _ => (1137284, 245142286, 87108072, 62644359554)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 10) (b.u - 4)
  | 0, _ => groupStats_374_118_58.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_229_65_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 10 10 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 10 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 21435⟩
  | 1 => ⟨239, 75, 34, 3200000, 21425⟩
  | _ => ⟨384, 128, 62, 4200000, 21435⟩
private def bonds : List AQInterval := [⟨0, 319, 5, 1421471, 2929705, 115094225295, 112393787625, 0⟩, ⟨1, 211, 2, 2929706, 5601749, 62194785870, 62022660168, 0⟩]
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
  | 0 => (baseRank_118_58, tailRank_118_58)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
  | _ => (baseRank_118_58, tailRank_118_58)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => rank_eq_118_58.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1133685, 243796260, 86825580, 62140945830)
  | 1 => (219294, 28458186, 9232110, 4419226824)
  | _ => (1133685, 243796260, 86825580, 62140945830)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 10) (b.u - 4)
  | 0, _ => groupStats_373_118_58.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_228_65_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 11 10 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 10 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 6711⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨384, 128, 62, 4200000, 6711⟩
private def bonds : List AQInterval := [⟨0, 321, 5, 1552542, 3169593, 24399425295, 21707560443, 0⟩, ⟨1, 179, 1, 3169594, 5601749, 214300616985, 214201373337, 0⟩]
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
  | 0 => (baseRank_118_58, tailRank_118_58)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
  | _ => (baseRank_118_58, tailRank_118_58)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => rank_eq_118_58.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1130086, 242453833, 86543088, 61640220559)
  | 1 => (218178, 28203738, 9184060, 4361212680)
  | _ => (1130086, 242453833, 86543088, 61640220559)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 10) (b.u - 4)
  | 0, _ => groupStats_372_118_58.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_227_65_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 12 10 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 10 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 245, 3, 1683613, 3355714, 32039288071, 31451977238, 0⟩, ⟨1, 179, 1, 3355715, 5601749, 204719818455, 204622347015, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_78_39, Koala7000.Anchor25QCert.UpperLow7040.tailRank_78_39)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_78_39, Koala7000.Anchor25QCert.UpperLow7040.tailRank_78_39)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_78_39.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (372800, 57570800, 18898620, 10626650800)
  | 1 => (217062, 27950406, 9136010, 4303706316)
  | _ => (372800, 57570800, 18898620, 10626650800)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 10) (b.u - 4)
  | 0, _ => groupStats_271_78_39.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_226_65_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 13 10 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 10 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 248, 3, 1814684, 3512318, 20645941721, 20060892467, 0⟩, ⟨1, 179, 1, 3512319, 5601749, 195139019925, 195043320693, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_78_39, Koala7000.Anchor25QCert.UpperLow7040.tailRank_78_39)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_78_39, Koala7000.Anchor25QCert.UpperLow7040.tailRank_78_39)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_78_39.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (371200, 57137200, 18815680, 10509145200)
  | 1 => (215946, 27698190, 9087960, 4246705500)
  | _ => (371200, 57137200, 18815680, 10509145200)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 10) (b.u - 4)
  | 0, _ => groupStats_270_78_39.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_225_65_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 14 10 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 10 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 241000⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 258, 3, 1945755, 3331593, 117675016547, 116980239560, 0⟩, ⟨1, 206, 2, 3331594, 5601749, 27798011949, 27640506963, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_83_39, Koala7000.Anchor25QCert.UpperLow7040.tailRank_83_39)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_83_39, Koala7000.Anchor25QCert.UpperLow7040.tailRank_83_39)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_83_39.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (440100, 71574600, 23696280, 13899035100)
  | 1 => (214830, 27447090, 9039910, 4190208000)
  | _ => (440100, 71574600, 23696280, 13899035100)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 10) (b.u - 4)
  | 0, _ => groupStats_285_83_39.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_224_65_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 15 10 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 10 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 262, 3, 2076826, 3577972, 91111836862, 90420355369, 0⟩, ⟨1, 211, 2, 3577973, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_83_39, Koala7000.Anchor25QCert.UpperLow7040.tailRank_83_39)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_83_39, Koala7000.Anchor25QCert.UpperLow7040.tailRank_83_39)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_83_39.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (438300, 71061600, 23597140, 13752830100)
  | 1 => (213714, 27197106, 8991860, 4134211584)
  | _ => (438300, 71061600, 23597140, 13752830100)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 10) (b.u - 4)
  | 0, _ => groupStats_284_83_39.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_223_65_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 16 10 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 16 10 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 4618⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨360, 122, 59, 4100000, 4618⟩
private def bonds : List AQInterval := [⟨0, 318, 4, 2207897, 3772100, 257669519751, 256382010639, 0⟩, ⟨1, 214, 2, 3772101, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_112_55, tailRank_112_55)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
  | _ => (baseRank_112_55, tailRank_112_55)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => rank_eq_112_55.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (935424, 185737692, 67922232, 43598068836)
  | 1 => (212598, 26948238, 8943810, 4078714020)
  | _ => (935424, 185737692, 67922232, 43598068836)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 10) (b.u - 4)
  | 0, _ => groupStats_343_112_55.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_222_65_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 17 10 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 10 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 31889⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨360, 122, 59, 4100000, 31889⟩
private def bonds : List AQInterval := [⟨0, 324, 4, 2338968, 3937263, 199088690440, 197795217197, 0⟩, ⟨1, 213, 2, 3937264, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_112_55, tailRank_112_55)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
  | _ => (baseRank_112_55, tailRank_112_55)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => rank_eq_112_55.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (932176, 184623628, 67680284, 43215944884)
  | 1 => (211482, 26700486, 8895760, 4023713076)
  | _ => (932176, 184623628, 67680284, 43215944884)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 10) (b.u - 4)
  | 0, _ => groupStats_342_112_55.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_221_65_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 18 10 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 18 10 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 71150⟩
  | 1 => ⟨239, 75, 34, 3200000, 241049⟩
  | _ => ⟨360, 122, 59, 4100000, 71150⟩
private def bonds : List AQInterval := [⟨0, 327, 4, 2470039, 4082600, 150219392000, 148375469920, 0⟩, ⟨1, 212, 2, 4082601, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_112_55, tailRank_112_55)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
  | _ => (baseRank_112_55, tailRank_112_55)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => rank_eq_112_55.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (928928, 183512812, 67438336, 42836045812)
  | 1 => (210366, 26453850, 8847710, 3969206520)
  | _ => (928928, 183512812, 67438336, 42836045812)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 10) (b.u - 4)
  | 0, _ => groupStats_341_112_55.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_220_65_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 19 10 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 19 10 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 9811⟩
  | 1 => ⟨239, 75, 34, 3200000, 241078⟩
  | _ => ⟨384, 128, 62, 4200000, 9811⟩
private def bonds : List AQInterval := [⟨0, 337, 4, 2601110, 4206902, 291900564770, 290429786563, 0⟩, ⟨1, 212, 2, 4206903, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_118_58, tailRank_118_58)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
  | _ => (baseRank_118_58, tailRank_118_58)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => rank_eq_118_58.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1101294, 231843981, 84283152, 57730338939)
  | 1 => (209250, 26208330, 8799660, 3915192120)
  | _ => (1101294, 231843981, 84283152, 57730338939)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 10) (b.u - 4)
  | 0, _ => groupStats_364_118_58.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_219_65_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 20 10 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 10 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 47589⟩
  | 1 => ⟨239, 75, 34, 3200000, 241066⟩
  | _ => ⟨384, 128, 62, 4200000, 47589⟩
private def bonds : List AQInterval := [⟨0, 341, 4, 2732181, 4243888, 216321564770, 214857930578, 0⟩, ⟨1, 213, 2, 4243889, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_118_58, tailRank_118_58)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
  | _ => (baseRank_118_58, tailRank_118_58)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => rank_eq_118_58.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1097695, 230533945, 84000660, 57253485835)
  | 1 => (208134, 25963926, 8751610, 3861667644)
  | _ => (1097695, 230533945, 84000660, 57253485835)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 10) (b.u - 4)
  | 0, _ => groupStats_363_118_58.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_218_65_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 21 10 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 10 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 14465⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 128, 62, 4200000, 14465⟩
private def bonds : List AQInterval := [⟨0, 339, 4, 2863252, 4038700, 205229397801, 203779925393, 0⟩, ⟨1, 215, 2, 4038701, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_118_58, tailRank_118_58)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
  | _ => (baseRank_118_58, tailRank_118_58)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => rank_eq_118_58.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1094096, 229227508, 83718168, 56779249204)
  | 1 => (207018, 25720638, 8703560, 3808630860)
  | _ => (1094096, 229227508, 83718168, 56779249204)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 10) (b.u - 4)
  | 0, _ => groupStats_362_118_58.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_217_65_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 22 10 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 10 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 71139⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 128, 62, 4200000, 71139⟩
private def bonds : List AQInterval := [⟨0, 345, 4, 2994323, 4519629, 137422780236, 135258143691, 0⟩, ⟨1, 216, 2, 4519630, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_118_58, tailRank_118_58)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
  | _ => (baseRank_118_58, tailRank_118_58)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => rank_eq_118_58.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1090497, 227924670, 83435676, 56307621848)
  | 1 => (205902, 25478466, 8655510, 3756079536)
  | _ => (1090497, 227924670, 83435676, 56307621848)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 10) (b.u - 4)
  | 0, _ => groupStats_361_118_58.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_216_65_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 23 10 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 10 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 106443⟩
  | 1 => ⟨239, 75, 34, 3200000, 241100⟩
  | _ => ⟨384, 128, 62, 4200000, 106443⟩
private def bonds : List AQInterval := [⟨0, 349, 4, 3125394, 4659467, 61843780236, 59686287706, 0⟩, ⟨1, 216, 2, 4659468, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_118_58, tailRank_118_58)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
  | _ => (baseRank_118_58, tailRank_118_58)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => rank_eq_118_58.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1086898, 226625431, 83153184, 55838596569)
  | 1 => (204786, 25237410, 8607460, 3704011440)
  | _ => (1086898, 226625431, 83153184, 55838596569)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 10) (b.u - 4)
  | 0, _ => groupStats_360_118_58.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_215_65_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 24 10 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 10 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 71126⟩
  | 1 => ⟨239, 75, 34, 3200000, 241110⟩
  | _ => ⟨384, 128, 62, 4200000, 71126⟩
private def bonds : List AQInterval := [⟨0, 353, 4, 3256465, 4706487, 0, 0, 0⟩, ⟨1, 216, 2, 4706488, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_118_58, tailRank_118_58)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
  | _ => (baseRank_118_58, tailRank_118_58)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => rank_eq_118_58.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1083299, 225329791, 82870692, 55372166169)
  | 1 => (203670, 24997470, 8559410, 3652424340)
  | _ => (1083299, 225329791, 82870692, 55372166169)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 10) (b.u - 4)
  | 0, _ => groupStats_359_118_58.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_214_65_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 25 10 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 10 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p25

namespace p26
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 214, 2, 3387536, 4375679, 38306788735, 38138764043, 0⟩, ⟨0, 220, 2, 4375680, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_30.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (202554, 24758646, 8511360, 3601316004)
  | _ => (202554, 24758646, 8511360, 3601316004)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 26) (b.w - 10) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_213_65_30.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 26 10 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 26 10 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p26

namespace p27
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 2329⟩
  | _ => ⟨239, 75, 34, 3200000, 2329⟩
private def bonds : List AQInterval := [⟨0, 216, 2, 3518607, 5601749, 26579613483, 26339961925, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_30.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (201438, 24520938, 8463310, 3550684200)
  | _ => (201438, 24520938, 8463310, 3550684200)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 27) (b.w - 10) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_212_65_30.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 27 10 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 27 10 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p27

namespace p28
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 2329⟩
  | _ => ⟨239, 75, 34, 3200000, 2329⟩
private def bonds : List AQInterval := [⟨0, 218, 2, 3649678, 5601749, 16879588735, 16714222355, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_30.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (200322, 24284346, 8415260, 3500526696)
  | _ => (200322, 24284346, 8415260, 3500526696)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 28) (b.w - 10) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_211_65_30.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 28 10 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 28 10 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p28

namespace p29
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 2329⟩
  | _ => ⟨239, 75, 34, 3200000, 2329⟩
private def bonds : List AQInterval := [⟨0, 220, 2, 3780749, 5601749, 6165988735, 6001951511, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_30.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (199206, 24048870, 8367210, 3450841260)
  | _ => (199206, 24048870, 8367210, 3450841260)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 29) (b.w - 10) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_210_65_30.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 29 10 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 29 10 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p29

namespace p30
private def book : Nat → BankSpec
  | 0 => ⟨255, 74, 34, 3200000, 2329⟩
  | _ => ⟨255, 74, 34, 3200000, 2329⟩
private def bonds : List AQInterval := [⟨0, 232, 2, 3911820, 5601749, 9407371470, 9156677880, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_74_34, Koala7000.Anchor25QCert.RegularTail7040.tailRank_74_34)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_74_34, Koala7000.Anchor25QCert.RegularTail7040.tailRank_74_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_74_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (314265, 45709055, 15059380, 7942209835)
  | _ => (314265, 45709055, 15059380, 7942209835)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_255_74_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_30)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_30)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_30.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (210490, 26949230, 8733320, 4129592460)
  | _ => (210490, 26949230, 8733320, 4129592460)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 30) (b.w - 10) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_225_64_30.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 30 10 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 30 10 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p30

namespace p31
private def book : Nat → BankSpec
  | 0 => ⟨259, 74, 36, 3200000, 2333⟩
  | _ => ⟨259, 74, 36, 3200000, 2333⟩
private def bonds : List AQInterval := [⟨0, 234, 2, 4042891, 5601749, 66556422, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.TailLow7040.baseRank_74_36, Koala7000.Anchor25QCert.TailLow7040.tailRank_74_36)
  | _ => (Koala7000.Anchor25QCert.TailLow7040.baseRank_74_36, Koala7000.Anchor25QCert.TailLow7040.tailRank_74_36)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.TailLow7040.rank_eq_74_36.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (321789, 47451131, 15469885, 8369284079)
  | _ => (321789, 47451131, 15469885, 8369284079)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.TailLow7040.groupStats_259_74_36.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_32, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_32)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_32, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_32)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (214533, 27790554, 8921264, 4313187054)
  | _ => (214533, 27790554, 8921264, 4313187054)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 31) (b.w - 10) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_228_64_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 31 10 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 31 10 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 2329⟩
  | 1 => ⟨269, 77, 38, 3200000, 2346⟩
  | _ => ⟨239, 75, 34, 3200000, 2329⟩
private def bonds : List AQInterval := [⟨0, 223, 2, 4173962, 4182519, 0, 0, 0⟩, ⟨1, 243, 2, 4182520, 5601749, 16197907057, 16000199072, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 1 => (Koala7000.Anchor25QCert.TailLow7040.baseRank_77_38, Koala7000.Anchor25QCert.TailLow7040.tailRank_77_38)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.TailLow7040.rank_eq_77_38.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (361140, 55322540, 18072860, 10134431840)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.TailLow7040.groupStats_269_77_38.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_67_34, Koala7000.Anchor25QCert.RegularTail7040.tailRank_67_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_30.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_67_34.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (195858, 23349138, 8223060, 3304595040)
  | 1 => (243355, 32795805, 10593380, 5291878235)
  | _ => (195858, 23349138, 8223060, 3304595040)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 32) (b.w - 10) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_207_65_30.symm
  | 1, _ => groupStats_237_67_34.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 32 10 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 32 10 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p32

namespace p33
private def book : Nat → BankSpec
  | 0 => ⟨267, 84, 38, 3200000, 2351⟩
  | _ => ⟨267, 84, 38, 3200000, 2351⟩
private def bonds : List AQInterval := [⟨0, 240, 2, 4305033, 5601749, 37093852026, 36871704324, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_84_38, Koala7000.Anchor25QCert.RegularTail7040.tailRank_84_38)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_84_38, Koala7000.Anchor25QCert.RegularTail7040.tailRank_84_38)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_84_38.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (414258, 63718135, 22467406, 11627995379)
  | _ => (414258, 63718135, 22467406, 11627995379)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_267_84_38.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_74_34, Koala7000.Anchor25QCert.RegularTail7040.tailRank_74_34)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_74_34, Koala7000.Anchor25QCert.RegularTail7040.tailRank_74_34)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_74_34.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (284130, 38325980, 13582030, 6132251510)
  | _ => (284130, 38325980, 13582030, 6132251510)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 33) (b.w - 10) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_234_74_34.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 33 10 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 33 10 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p33

namespace p34
private def book : Nat → BankSpec
  | 0 => ⟨267, 84, 38, 3200000, 2351⟩
  | _ => ⟨267, 84, 38, 3200000, 2351⟩
private def bonds : List AQInterval := [⟨0, 240, 2, 4436104, 5601749, 36978652026, 36756518616, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_84_38, Koala7000.Anchor25QCert.RegularTail7040.tailRank_84_38)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_84_38, Koala7000.Anchor25QCert.RegularTail7040.tailRank_84_38)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_84_38.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (414258, 63718135, 22467406, 11627995379)
  | _ => (414258, 63718135, 22467406, 11627995379)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_267_84_38.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_74_34, Koala7000.Anchor25QCert.RegularTail7040.tailRank_74_34)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_74_34, Koala7000.Anchor25QCert.RegularTail7040.tailRank_74_34)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_74_34.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (282695, 37990190, 13511680, 6053676650)
  | _ => (282695, 37990190, 13511680, 6053676650)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 34) (b.w - 10) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_233_74_34.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 34 10 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 34 10 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p34

namespace p35
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 31944⟩
  | _ => ⟨360, 122, 59, 4100000, 31944⟩
private def bonds : List AQInterval := [⟨0, 328, 3, 4567175, 5601749, 60251400240, 59372261208, 0⟩]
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
  | 0 => (baseRank_112_55, tailRank_112_55)
  | _ => (baseRank_112_55, tailRank_112_55)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => rank_eq_112_55.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (876960, 166181484, 63567168, 37054943604)
  | _ => (876960, 166181484, 63567168, 37054943604)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 35) (b.w - 10) (b.u - 4)
  | 0, _ => groupStats_325_112_55.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 35 10 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 35 10 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p35

namespace p36
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 47677⟩
  | _ => ⟨360, 122, 59, 4100000, 47677⟩
private def bonds : List AQInterval := [⟨0, 330, 3, 4698246, 5601749, 1055611655, 186736264, 0⟩]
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
  | 0 => (baseRank_112_55, tailRank_112_55)
  | _ => (baseRank_112_55, tailRank_112_55)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => rank_eq_112_55.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (873712, 165125884, 63325220, 36711873604)
  | _ => (873712, 165125884, 63325220, 36711873604)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 36) (b.w - 10) (b.u - 4)
  | 0, _ => groupStats_324_112_55.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 36 10 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 36 10 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p36

namespace p37
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 47678⟩
  | _ => ⟨360, 122, 59, 4100000, 47678⟩
private def bonds : List AQInterval := [⟨0, 332, 3, 4829317, 5601749, 12195288840, 11316277245, 0⟩]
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
  | 0 => (baseRank_112_55, tailRank_112_55)
  | _ => (baseRank_112_55, tailRank_112_55)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => rank_eq_112_55.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (870464, 164073532, 63083272, 36370911556)
  | _ => (870464, 164073532, 63083272, 36370911556)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 37) (b.w - 10) (b.u - 4)
  | 0, _ => groupStats_323_112_55.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 37 10 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 37 10 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p37

namespace p38
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 71272⟩
  | _ => ⟨360, 122, 59, 4100000, 71272⟩
private def bonds : List AQInterval := [⟨0, 335, 3, 4960388, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_112_55, tailRank_112_55)
  | _ => (baseRank_112_55, tailRank_112_55)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => rank_eq_112_55.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (867216, 163024428, 62841324, 36032050964)
  | _ => (867216, 163024428, 62841324, 36032050964)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 38) (b.w - 10) (b.u - 4)
  | 0, _ => groupStats_322_112_55.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 38 10 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 38 10 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p38

namespace p39
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 31947⟩
  | _ => ⟨360, 122, 59, 4100000, 31947⟩
private def bonds : List AQInterval := [⟨0, 336, 3, 5091459, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_112_55, tailRank_112_55)
  | _ => (baseRank_112_55, tailRank_112_55)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => rank_eq_112_55.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (863968, 161978572, 62599376, 35695285332)
  | _ => (863968, 161978572, 62599376, 35695285332)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 39) (b.w - 10) (b.u - 4)
  | 0, _ => groupStats_321_112_55.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 39 10 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 39 10 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p39

namespace p40
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 14479⟩
  | _ => ⟨384, 128, 62, 4200000, 14479⟩
private def bonds : List AQInterval := [⟨0, 351, 3, 5222530, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_118_58, tailRank_118_58)
  | _ => (baseRank_118_58, tailRank_118_58)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => rank_eq_118_58.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1029314, 206327071, 78633312, 48682201009)
  | _ => (1029314, 206327071, 78633312, 48682201009)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 40) (b.w - 10) (b.u - 4)
  | 0, _ => groupStats_344_118_58.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 40 10 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 40 10 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p40

namespace p41
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 1500⟩
  | _ => ⟨360, 122, 59, 4100000, 1500⟩
private def bonds : List AQInterval := [⟨0, 347, 3, 5353601, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_112_55, tailRank_112_55)
  | _ => (baseRank_112_55, tailRank_112_55)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => rank_eq_112_55.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (857472, 159896604, 62115480, 35028012964)
  | _ => (857472, 159896604, 62115480, 35028012964)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 41) (b.w - 10) (b.u - 4)
  | 0, _ => groupStats_319_112_55.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 41 10 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 41 10 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p41

theorem choose (d : Nat) (hd : 10 - 4 ≤ d) (hdHi : d ≤ 41)
    (hLive : lamStartExact d 10 2601 2900 ≤ 5601749) (hReg : Regular d 10 4) : HasBook d 10 4 := by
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

end R10H4

end Koala7000.Anchor25QCert.W11Regular7040

end BundlePiece3

section BundlePiece4

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.W11Regular7040

namespace R10H5

namespace p5
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 241004⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 195, 3, 635045, 2004272, 16133176443, 15776643885, 0⟩, ⟨1, 191, 2, 2004273, 4512384, 94278014877, 94113424632, 0⟩, ⟨0, 220, 2, 4512385, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_29.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (224775, 29846420, 9444490, 4752375830)
  | 1 => (224775, 29846420, 9444490, 4752375830)
  | _ => (224775, 29846420, 9444490, 4752375830)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 5) (b.w - 10) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_234_65_29.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_234_65_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 5 10 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 5 10 5 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p5

namespace p6
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 241089⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 191, 3, 766116, 1823513, 2736684887, 2381814332, 0⟩, ⟨1, 195, 3, 1823514, 3581634, 0, 0, 0⟩, ⟨0, 217, 2, 3581635, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_29.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (223665, 29586680, 9396815, 4691596670)
  | 1 => (223665, 29586680, 9396815, 4691596670)
  | _ => (223665, 29586680, 9396815, 4691596670)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 6) (b.w - 10) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_233_65_29.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_233_65_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 6 10 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 6 10 5 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p6

namespace p7
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨384, 128, 62, 4200000, 159719⟩
  | 2 => ⟨239, 75, 34, 3200000, 241017⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 201, 3, 897187, 1552282, 0, 0, 0⟩, ⟨1, 300, 5, 1552283, 2959835, 66641505640, 65009745124, 0⟩, ⟨2, 201, 2, 2959836, 5601749, 40998014877, 40840034682, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 1 => (baseRank_128_62, tailRank_128_62)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 1, _ => rank_eq_128_62.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (1354941, 302019585, 112370853, 79431072063)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 1, _ => groupStats_384_128_62.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
  | 1 => (baseRank_118_57, tailRank_118_57)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_29.symm
  | 1, _ => rank_eq_118_57.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_29.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (222555, 29328050, 9349140, 4631335880)
  | 1 => (1147124, 248993333, 87843581, 64117207713)
  | 2 => (222555, 29328050, 9349140, 4631335880)
  | _ => (222555, 29328050, 9349140, 4631335880)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 7) (b.w - 10) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_232_65_29.symm
  | 1, _ => groupStats_377_118_57.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_232_65_29.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 7 10 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 7 10 5 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p7

namespace p8
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 21419⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 128, 62, 4200000, 21419⟩
private def bonds : List AQInterval := [⟨0, 317, 5, 1028258, 2374331, 363137825295, 360413941599, 0⟩, ⟨1, 194, 2, 2374332, 4390262, 19547164487, 19308385393, 0⟩, ⟨1, 223, 2, 4390263, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_118_57, tailRank_118_57)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
  | _ => (baseRank_118_57, tailRank_118_57)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 5)
  | 0, _ => rank_eq_118_57.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1143528, 247637641, 87561440, 63606111829)
  | 1 => (221445, 29070530, 9301465, 4571591240)
  | _ => (1143528, 247637641, 87561440, 63606111829)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 8) (b.w - 10) (b.u - 5)
  | 0, _ => groupStats_376_118_57.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_231_65_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 8 10 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 8 10 5 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p8

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 71075⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 128, 62, 4200000, 71075⟩
private def bonds : List AQInterval := [⟨0, 321, 5, 1159329, 2408451, 272518625295, 269803307271, 0⟩, ⟨1, 200, 2, 2408452, 4199476, 79554800286, 79386244011, 0⟩, ⟨1, 222, 2, 4199477, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_118_57, tailRank_118_57)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
  | _ => (baseRank_118_57, tailRank_118_57)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 5)
  | 0, _ => rank_eq_118_57.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1139932, 246285545, 87279299, 63097723733)
  | 1 => (220335, 28814120, 9253790, 4512360530)
  | _ => (1139932, 246285545, 87279299, 63097723733)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 10) (b.u - 5)
  | 0, _ => groupStats_375_118_57.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_230_65_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 9 10 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 9 10 5 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 1500⟩
  | 1 => ⟨384, 128, 62, 4200000, 106595⟩
  | 2 => ⟨239, 75, 34, 3200000, 240975⟩
  | _ => ⟨384, 128, 62, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 323, 5, 1290400, 1987724, 174526510382, 171820454946, 0⟩, ⟨1, 307, 4, 1987725, 3132481, 418535065472, 417171696012, 0⟩, ⟨2, 205, 2, 3132482, 5601749, 32927609025, 32768306820, 0⟩]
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
  | 0 => (baseRank_118_57, tailRank_118_57)
  | 1 => (baseRank_118_57, tailRank_118_57)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
  | _ => (baseRank_118_57, tailRank_118_57)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 5)
  | 0, _ => rank_eq_118_57.symm
  | 1, _ => rank_eq_118_57.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_29.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1136336, 244937045, 86997158, 62592036233)
  | 1 => (1136336, 244937045, 86997158, 62592036233)
  | 2 => (219225, 28558820, 9206115, 4453641530)
  | _ => (1136336, 244937045, 86997158, 62592036233)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 10) (b.u - 5)
  | 0, _ => groupStats_374_118_57.symm
  | 1, _ => groupStats_374_118_57.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_229_65_29.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 10 10 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 10 5 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 6711⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨384, 128, 62, 4200000, 6711⟩
private def bonds : List AQInterval := [⟨0, 318, 5, 1421471, 2954658, 91280225295, 88582038615, 0⟩, ⟨1, 211, 2, 2954659, 5601749, 34996289930, 34755594179, 0⟩]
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
  | 0 => (baseRank_118_57, tailRank_118_57)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
  | _ => (baseRank_118_57, tailRank_118_57)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 5)
  | 0, _ => rank_eq_118_57.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1132740, 243592141, 86715017, 62089042137)
  | 1 => (218115, 28304630, 9158440, 4395432020)
  | _ => (1132740, 243592141, 86715017, 62089042137)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 10) (b.u - 5)
  | 0, _ => groupStats_373_118_57.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_228_65_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 11 10 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 10 5 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 21436⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨384, 128, 62, 4200000, 21436⟩
private def bonds : List AQInterval := [⟨0, 322, 5, 1552542, 3183446, 661025295, 0, 0⟩, ⟨1, 179, 1, 3183447, 5601749, 209999816985, 209901106905, 0⟩]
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
  | 0 => (baseRank_118_57, tailRank_118_57)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
  | _ => (baseRank_118_57, tailRank_118_57)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 5)
  | 0, _ => rank_eq_118_57.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1129144, 242250833, 86432876, 61588734253)
  | 1 => (217005, 28051550, 9110765, 4337729780)
  | _ => (1129144, 242250833, 86432876, 61588734253)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 10) (b.u - 5)
  | 0, _ => groupStats_372_118_57.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_227_65_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 12 10 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 10 5 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 245, 3, 1683613, 3362926, 29522485541, 28935674293, 0⟩, ⟨1, 179, 1, 3362927, 5601749, 200495818455, 200398871055, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_78_38, Koala7000.Anchor25QCert.RegularTail7040.tailRank_78_38)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_78_38, Koala7000.Anchor25QCert.RegularTail7040.tailRank_78_38)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_78_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (372567, 57534685, 18880446, 10619998883)
  | 1 => (215895, 27799580, 9063090, 4280532590)
  | _ => (372567, 57534685, 18880446, 10619998883)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 10) (b.u - 5)
  | 0, _ => groupStats_271_78_38.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_226_65_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 13 10 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 10 5 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 241006⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 256, 3, 1814684, 3178438, 126864538058, 126168620996, 0⟩, ⟨1, 204, 2, 3178439, 5507820, 31628411949, 31470431754, 0⟩, ⟨2, 231, 2, 5507821, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_83_38, Koala7000.Anchor25QCert.HighRoute7040.tailRank_83_38)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_83_38, Koala7000.Anchor25QCert.HighRoute7040.tailRank_83_38)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_83_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_29.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_29.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (440427, 71848205, 23676861, 13999373453)
  | 1 => (214785, 27548720, 9015415, 4223838230)
  | 2 => (214785, 27548720, 9015415, 4223838230)
  | _ => (440427, 71848205, 23676861, 13999373453)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 10) (b.u - 5)
  | 0, _ => groupStats_286_83_38.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_225_65_29.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_225_65_29.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 14 10 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 10 5 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 240967⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 259, 3, 1945755, 3455900, 87103761794, 86412777553, 0⟩, ⟨1, 209, 2, 3455901, 5601749, 11615609025, 11458950840, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_83_38, Koala7000.Anchor25QCert.HighRoute7040.tailRank_83_38)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_83_38, Koala7000.Anchor25QCert.HighRoute7040.tailRank_83_38)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_83_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (438633, 71335121, 23578204, 13852631429)
  | 1 => (213675, 27298970, 8967740, 4167644480)
  | _ => (438633, 71335121, 23578204, 13852631429)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 10) (b.u - 5)
  | 0, _ => groupStats_285_83_38.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_224_65_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 15 10 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 10 5 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 262, 3, 2076826, 3658811, 58992828515, 58305331786, 0⟩, ⟨1, 213, 2, 3658812, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_83_38, Koala7000.Anchor25QCert.HighRoute7040.tailRank_83_38)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_83_38, Koala7000.Anchor25QCert.HighRoute7040.tailRank_83_38)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_83_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (436839, 70823831, 23479547, 13706913779)
  | 1 => (212565, 27050330, 8920065, 4111949120)
  | _ => (436839, 70823831, 23479547, 13706913779)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 10) (b.u - 5)
  | 0, _ => groupStats_284_83_38.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_223_65_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 16 10 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 16 10 5 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 14440⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨360, 122, 59, 4100000, 14440⟩
private def bonds : List AQInterval := [⟨0, 321, 4, 2207897, 3820111, 257177475851, 255872586079, 0⟩, ⟨1, 215, 2, 3820112, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_112_54, tailRank_112_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
  | _ => (baseRank_112_54, tailRank_112_54)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 5)
  | 0, _ => rank_eq_112_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (934560, 185565325, 67826330, 43557709635)
  | 1 => (211455, 26802800, 8872390, 4056749930)
  | _ => (934560, 185565325, 67826330, 43557709635)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 10) (b.u - 5)
  | 0, _ => groupStats_343_112_54.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_222_65_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 17 10 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 10 5 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 47594⟩
  | 1 => ⟨239, 75, 34, 3200000, 241022⟩
  | _ => ⟨360, 122, 59, 4100000, 47594⟩
private def bonds : List AQInterval := [⟨0, 324, 4, 2338968, 3962121, 186727190440, 185434914152, 0⟩, ⟨1, 212, 2, 3962122, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_112_54, tailRank_112_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
  | _ => (baseRank_112_54, tailRank_112_54)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 5)
  | 0, _ => rank_eq_112_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (931315, 184452290, 67584715, 43175938630)
  | 1 => (210345, 26556380, 8824715, 4002044690)
  | _ => (931315, 184452290, 67584715, 43175938630)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 10) (b.u - 5)
  | 0, _ => groupStats_342_112_54.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_221_65_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 18 10 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 18 10 5 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 14452⟩
  | 1 => ⟨239, 75, 34, 3200000, 241051⟩
  | _ => ⟨384, 128, 62, 4200000, 14452⟩
private def bonds : List AQInterval := [⟨0, 341, 4, 2470039, 4088425, 393280034060, 391747781197, 0⟩, ⟨1, 212, 2, 4088426, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_118_57, tailRank_118_57)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
  | _ => (baseRank_118_57, tailRank_118_57)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 5)
  | 0, _ => rank_eq_118_57.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1103972, 232962365, 84457889, 58161188873)
  | 1 => (209235, 26311070, 8777040, 3947831180)
  | _ => (1103972, 232962365, 84457889, 58161188873)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 10) (b.u - 5)
  | 0, _ => groupStats_365_118_57.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_220_65_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 19 10 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 19 10 5 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 31893⟩
  | 1 => ⟨239, 75, 34, 3200000, 241044⟩
  | _ => ⟨384, 128, 62, 4200000, 31893⟩
private def bonds : List AQInterval := [⟨0, 339, 4, 2601110, 4151281, 288679131870, 287195596862, 0⟩, ⟨1, 213, 2, 4151282, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_118_57, tailRank_118_57)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
  | _ => (baseRank_118_57, tailRank_118_57)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 5)
  | 0, _ => rank_eq_118_57.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1100376, 231649825, 84175748, 57682111773)
  | 1 => (208125, 26066870, 8729365, 3894107180)
  | _ => (1100376, 231649825, 84175748, 57682111773)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 10) (b.u - 5)
  | 0, _ => groupStats_364_118_57.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_219_65_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 20 10 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 10 5 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 31901⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 128, 62, 4200000, 31901⟩
private def bonds : List AQInterval := [⟨0, 339, 4, 2732181, 4012652, 193641597801, 192193220716, 0⟩, ⟨1, 216, 2, 4012653, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_118_57, tailRank_118_57)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
  | _ => (baseRank_118_57, tailRank_118_57)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 5)
  | 0, _ => rank_eq_118_57.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1096780, 230340881, 83893607, 57205656157)
  | 1 => (207015, 25823780, 8681690, 3840870470)
  | _ => (1096780, 230340881, 83893607, 57205656157)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 10) (b.u - 5)
  | 0, _ => groupStats_363_118_57.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_218_65_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 21 10 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 10 5 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 71127⟩
  | 1 => ⟨239, 75, 34, 3200000, 241056⟩
  | _ => ⟨384, 128, 62, 4200000, 71127⟩
private def bonds : List AQInterval := [⟨0, 344, 4, 2863252, 4381395, 193849780236, 191679809996, 0⟩, ⟨1, 215, 2, 4381396, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_118_57, tailRank_118_57)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
  | _ => (baseRank_118_57, tailRank_118_57)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 5)
  | 0, _ => rank_eq_118_57.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1093184, 229035533, 83611466, 56731814833)
  | 1 => (205905, 25581800, 8634015, 3788118830)
  | _ => (1093184, 229035533, 83611466, 56731814833)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 10) (b.u - 5)
  | 0, _ => groupStats_362_118_57.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_217_65_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 22 10 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 10 5 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 106444⟩
  | 1 => ⟨239, 75, 34, 3200000, 241072⟩
  | _ => ⟨384, 128, 62, 4200000, 106444⟩
private def bonds : List AQInterval := [⟨0, 346, 4, 2994323, 4538379, 118333780236, 116170948056, 0⟩, ⟨1, 216, 2, 4538380, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_118_57, tailRank_118_57)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
  | _ => (baseRank_118_57, tailRank_118_57)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 5)
  | 0, _ => rank_eq_118_57.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1089588, 227733781, 83329325, 56260580609)
  | 1 => (204795, 25340930, 8586340, 3735850040)
  | _ => (1089588, 227733781, 83329325, 56260580609)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 10) (b.u - 5)
  | 0, _ => groupStats_361_118_57.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_216_65_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 23 10 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 10 5 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 2166⟩
  | 1 => ⟨239, 75, 34, 3200000, 241093⟩
  | _ => ⟨239, 75, 34, 3200000, 2166⟩
private def bonds : List AQInterval := [⟨0, 211, 2, 3125394, 4631093, 40607591610, 40440422850, 0⟩, ⟨1, 216, 2, 4631094, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_29.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (203685, 25101170, 8538665, 3684061880)
  | 1 => (203685, 25101170, 8538665, 3684061880)
  | _ => (203685, 25101170, 8538665, 3684061880)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 10) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_215_65_29.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_215_65_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 24 10 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 10 5 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 241042⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 213, 2, 3256465, 4500014, 29951591610, 29785744860, 0⟩, ⟨1, 217, 2, 4500015, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_29.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (202575, 24862520, 8490990, 3632752130)
  | 1 => (202575, 24862520, 8490990, 3632752130)
  | _ => (202575, 24862520, 8490990, 3632752130)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 10) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_214_65_29.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_214_65_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 25 10 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 10 5 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p25

namespace p26
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1136⟩
  | 1 => ⟨239, 75, 34, 3200000, 71590⟩
  | _ => ⟨239, 75, 34, 3200000, 1136⟩
private def bonds : List AQInterval := [⟨0, 218, 2, 3387536, 3953631, 28943404650, 28703459835, 0⟩, ⟨1, 219, 2, 3953632, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_29.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (201465, 24624980, 8443315, 3581918570)
  | 1 => (201465, 24624980, 8443315, 3581918570)
  | _ => (201465, 24624980, 8443315, 3581918570)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 26) (b.w - 10) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_213_65_29.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_213_65_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 26 10 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 26 10 5 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p26

namespace p27
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 2329⟩
  | _ => ⟨239, 75, 34, 3200000, 2329⟩
private def bonds : List AQInterval := [⟨0, 218, 2, 3518607, 5601749, 18006118385, 17767530477, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_29.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (200355, 24388550, 8395640, 3531558980)
  | _ => (200355, 24388550, 8395640, 3531558980)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 27) (b.w - 10) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_212_65_29.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 27 10 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 27 10 5 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p27

namespace p28
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 2329⟩
  | _ => ⟨239, 75, 34, 3200000, 2329⟩
private def bonds : List AQInterval := [⟨0, 219, 2, 3649678, 5601749, 7631404650, 7394103855, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_29.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (199245, 24153230, 8347965, 3481671140)
  | _ => (199245, 24153230, 8347965, 3481671140)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 28) (b.w - 10) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_211_65_29.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 28 10 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 28 10 5 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p28

namespace p29
private def book : Nat → BankSpec
  | 0 => ⟨255, 74, 34, 3200000, 2329⟩
  | _ => ⟨255, 74, 34, 3200000, 2329⟩
private def bonds : List AQInterval := [⟨0, 231, 2, 3780749, 5601749, 8402765261, 8229131356, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_74_34, Koala7000.Anchor25QCert.RegularTail7040.tailRank_74_34)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_74_34, Koala7000.Anchor25QCert.RegularTail7040.tailRank_74_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_74_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (314265, 45709055, 15059380, 7942209835)
  | _ => (314265, 45709055, 15059380, 7942209835)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_255_74_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_29, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_29)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_29, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_29)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_29.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (210600, 27068670, 8718915, 4165695810)
  | _ => (210600, 27068670, 8718915, 4165695810)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 29) (b.w - 10) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_226_64_29.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 29 10 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 29 10 5 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p29

namespace p30
private def book : Nat → BankSpec
  | 0 => ⟨255, 74, 34, 3200000, 2329⟩
  | _ => ⟨255, 74, 34, 3200000, 2329⟩
private def bonds : List AQInterval := [⟨0, 233, 2, 3911820, 5601749, 95371470, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_74_34, Koala7000.Anchor25QCert.RegularTail7040.tailRank_74_34)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_74_34, Koala7000.Anchor25QCert.RegularTail7040.tailRank_74_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_74_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (314265, 45709055, 15059380, 7942209835)
  | _ => (314265, 45709055, 15059380, 7942209835)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_255_74_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_29, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_29)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_29, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_29)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_29.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (209520, 26824590, 8673190, 4110533730)
  | _ => (209520, 26824590, 8673190, 4110533730)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 30) (b.w - 10) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_225_64_29.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 30 10 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 30 10 5 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p30

namespace p31
private def book : Nat → BankSpec
  | 0 => ⟨259, 74, 36, 3200000, 2333⟩
  | 1 => ⟨360, 122, 59, 4100000, 47698⟩
  | _ => ⟨259, 74, 36, 3200000, 2333⟩
private def bonds : List AQInterval := [⟨0, 234, 2, 4042891, 4293589, 0, 0, 0⟩, ⟨1, 318, 3, 4293590, 5601749, 135183045980, 134314810156, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.TailLow7040.baseRank_74_36, Koala7000.Anchor25QCert.TailLow7040.tailRank_74_36)
  | 1 => (baseRank_122_59, tailRank_122_59)
  | _ => (Koala7000.Anchor25QCert.TailLow7040.baseRank_74_36, Koala7000.Anchor25QCert.TailLow7040.tailRank_74_36)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.TailLow7040.rank_eq_74_36.symm
  | 1, _ => rank_eq_122_59.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (321789, 47451131, 15469885, 8369284079)
  | 1 => (1152000, 241264960, 90996920, 59536356160)
  | _ => (321789, 47451131, 15469885, 8369284079)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.TailLow7040.groupStats_259_74_36.symm
  | 1, _ => groupStats_360_122_59.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_31)
  | 1 => (baseRank_112_54, tailRank_112_54)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_31)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_31.symm
  | 1, _ => rank_eq_112_54.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (214336, 27764944, 8908656, 4309220656)
  | 1 => (889130, 170278130, 64443720, 38412830280)
  | _ => (214336, 27764944, 8908656, 4309220656)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 31) (b.w - 10) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_228_64_31.symm
  | 1, _ => groupStats_329_112_54.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 31 10 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 31 10 5 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨267, 84, 38, 3200000, 2351⟩
  | _ => ⟨267, 84, 38, 3200000, 2351⟩
private def bonds : List AQInterval := [⟨0, 240, 2, 4173962, 5601749, 45996244767, 45770110788, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_84_38, Koala7000.Anchor25QCert.RegularTail7040.tailRank_84_38)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_84_38, Koala7000.Anchor25QCert.RegularTail7040.tailRank_84_38)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_84_38.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (414258, 63718135, 22467406, 11627995379)
  | _ => (414258, 63718135, 22467406, 11627995379)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_267_84_38.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_74_33, Koala7000.Anchor25QCert.RegularTail7040.tailRank_74_33)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_74_33, Koala7000.Anchor25QCert.RegularTail7040.tailRank_74_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_74_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (284172, 38473771, 13553505, 6181138579)
  | _ => (284172, 38473771, 13553505, 6181138579)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 32) (b.w - 10) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_235_74_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 32 10 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 32 10 5 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p32

namespace p33
private def book : Nat → BankSpec
  | 0 => ⟨267, 84, 38, 3200000, 2351⟩
  | _ => ⟨267, 84, 38, 3200000, 2351⟩
private def bonds : List AQInterval := [⟨0, 239, 2, 4305033, 5601749, 26383455665, 26164081405, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_84_38, Koala7000.Anchor25QCert.RegularTail7040.tailRank_84_38)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_84_38, Koala7000.Anchor25QCert.RegularTail7040.tailRank_84_38)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_84_38.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (414258, 63718135, 22467406, 11627995379)
  | _ => (414258, 63718135, 22467406, 11627995379)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_267_84_38.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_74_33, Koala7000.Anchor25QCert.RegularTail7040.tailRank_74_33)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_74_33, Koala7000.Anchor25QCert.RegularTail7040.tailRank_74_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_74_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (282744, 38138191, 13483652, 6102277279)
  | _ => (282744, 38138191, 13483652, 6102277279)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 33) (b.w - 10) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_234_74_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 33 10 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 33 10 5 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p33

namespace p34
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 2353⟩
  | _ => ⟨360, 122, 59, 4100000, 2353⟩
private def bonds : List AQInterval := [⟨0, 326, 3, 4436104, 5601749, 110943788840, 110055215500, 0⟩]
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
  | 0 => (baseRank_112_54, tailRank_112_54)
  | _ => (baseRank_112_54, tailRank_112_54)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 5)
  | 0, _ => rank_eq_112_54.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (879395, 167085050, 63718875, 37365493550)
  | _ => (879395, 167085050, 63718875, 37365493550)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 34) (b.w - 10) (b.u - 5)
  | 0, _ => groupStats_326_112_54.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 34 10 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 34 10 5 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p34

namespace p35
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 2353⟩
  | _ => ⟨360, 122, 59, 4100000, 2353⟩
private def bonds : List AQInterval := [⟨0, 327, 3, 4567175, 5601749, 45983411655, 45110185938, 0⟩]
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
  | 0 => (baseRank_112_54, tailRank_112_54)
  | _ => (baseRank_112_54, tailRank_112_54)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 5)
  | 0, _ => rank_eq_112_54.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (876150, 166027180, 63477260, 37020627930)
  | _ => (876150, 166027180, 63477260, 37020627930)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 35) (b.w - 10) (b.u - 5)
  | 0, _ => groupStats_325_112_54.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 35 10 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 35 10 5 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p35

namespace p36
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 71269⟩
  | _ => ⟨360, 122, 59, 4100000, 71269⟩
private def bonds : List AQInterval := [⟨0, 331, 3, 4698246, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_112_54, tailRank_112_54)
  | _ => (baseRank_112_54, tailRank_112_54)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 5)
  | 0, _ => rank_eq_112_54.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (872905, 164972555, 63235645, 36677874805)
  | _ => (872905, 164972555, 63235645, 36677874805)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 36) (b.w - 10) (b.u - 5)
  | 0, _ => groupStats_324_112_54.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 36 10 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 36 10 5 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p36

namespace p37
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 47678⟩
  | _ => ⟨360, 122, 59, 4100000, 47678⟩
private def bonds : List AQInterval := [⟨0, 332, 3, 4829317, 5601749, 3806688840, 2928489507, 0⟩]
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
  | 0 => (baseRank_112_54, tailRank_112_54)
  | _ => (baseRank_112_54, tailRank_112_54)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 5)
  | 0, _ => rank_eq_112_54.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (869660, 163921175, 62994030, 36337227685)
  | _ => (869660, 163921175, 62994030, 36337227685)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 37) (b.w - 10) (b.u - 5)
  | 0, _ => groupStats_323_112_54.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 37 10 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 37 10 5 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p37

namespace p38
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 71272⟩
  | _ => ⟨360, 122, 59, 4100000, 71272⟩
private def bonds : List AQInterval := [⟨0, 335, 3, 4960388, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_112_54, tailRank_112_54)
  | _ => (baseRank_112_54, tailRank_112_54)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 5)
  | 0, _ => rank_eq_112_54.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (866415, 162873040, 62752415, 35998680080)
  | _ => (866415, 162873040, 62752415, 35998680080)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 38) (b.w - 10) (b.u - 5)
  | 0, _ => groupStats_322_112_54.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 38 10 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 38 10 5 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p38

namespace p39
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 6719⟩
  | _ => ⟨384, 128, 62, 4200000, 6719⟩
private def bonds : List AQInterval := [⟨0, 349, 3, 5091459, 5601749, 25634267520, 24626449672, 0⟩]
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
  | 0 => (baseRank_118_57, tailRank_118_57)
  | _ => (baseRank_118_57, tailRank_118_57)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 5)
  | 0, _ => rank_eq_118_57.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1032052, 207394805, 78815069, 49069529953)
  | _ => (1032052, 207394805, 78815069, 49069529953)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 39) (b.w - 10) (b.u - 5)
  | 0, _ => groupStats_345_118_57.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 39 10 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 39 10 5 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p39

namespace p40
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 14479⟩
  | _ => ⟨384, 128, 62, 4200000, 14479⟩
private def bonds : List AQInterval := [⟨0, 351, 3, 5222530, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_118_57, tailRank_118_57)
  | _ => (baseRank_118_57, tailRank_118_57)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 5)
  | 0, _ => rank_eq_118_57.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1028456, 206154185, 78532928, 48641516053)
  | _ => (1028456, 206154185, 78532928, 48641516053)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 40) (b.w - 10) (b.u - 5)
  | 0, _ => groupStats_344_118_57.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 40 10 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 40 10 5 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p40

namespace p41
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 1500⟩
  | _ => ⟨360, 122, 59, 4100000, 1500⟩
private def bonds : List AQInterval := [⟨0, 347, 3, 5353601, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_112_54, tailRank_112_54)
  | _ => (baseRank_112_54, tailRank_112_54)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 5)
  | 0, _ => rank_eq_112_54.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (856680, 159748105, 62027570, 34995569455)
  | _ => (856680, 159748105, 62027570, 34995569455)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 41) (b.w - 10) (b.u - 5)
  | 0, _ => groupStats_319_112_54.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 41 10 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 41 10 5 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p41

theorem choose (d : Nat) (hd : 10 - 5 ≤ d) (hdHi : d ≤ 41)
    (hLive : lamStartExact d 10 2601 2900 ≤ 5601749) (hReg : Regular d 10 5) : HasBook d 10 5 := by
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

end R10H5

end Koala7000.Anchor25QCert.W11Regular7040

end BundlePiece4

section BundlePiece5

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.W11Regular7040

namespace R11H1

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 240922⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 250, 3, 1287499, 2901237, 118595411447, 117900520274, 0⟩, ⟨1, 205, 2, 2901238, 5601749, 26562803193, 26401975317, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_82_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_82_42)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_33, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_82_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_82_42)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_82_42.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (441000, 72726339, 23517928, 14354946459)
  | 1 => (215622, 28039935, 8967552, 4370295303)
  | _ => (441000, 72726339, 23517928, 14354946459)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 11) (b.u - 1)
  | 0, _ => groupStats_290_82_42.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_229_64_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 10 11 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 11 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 254, 3, 1418570, 3119104, 97120260132, 96428033219, 0⟩, ⟨1, 178, 1, 3119105, 5601749, 196166218455, 196069808196, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_82_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_82_42)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_33, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_82_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_82_42)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_82_42.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (439236, 72214779, 23421783, 14206594059)
  | 1 => (214533, 27790554, 8921264, 4313187054)
  | _ => (439236, 72214779, 23421783, 14206594059)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 11) (b.u - 1)
  | 0, _ => groupStats_289_82_42.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_228_64_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 11 11 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 11 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 257, 3, 1549641, 3299855, 73275463846, 72586195179, 0⟩, ⟨1, 176, 1, 3299856, 5601749, 182399822865, 182306871270, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_82_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_82_42)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_33, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_82_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_82_42)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_82_42.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (437472, 71704983, 23325638, 14059263015)
  | 1 => (213444, 27542262, 8874976, 4256576478)
  | _ => (437472, 71704983, 23325638, 14059263015)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 11) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_288_82_42.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_227_64_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 12 11 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 11 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 21420⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨360, 122, 59, 4100000, 21420⟩
private def bonds : List AQInterval := [⟨0, 309, 4, 1680712, 3459648, 247225392000, 245372076900, 0⟩, ⟨1, 176, 1, 3459649, 5601749, 173164624335, 173073402072, 0⟩]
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
  | 0 => (baseRank_111_58, tailRank_111_58)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_33, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_33)
  | _ => (baseRank_111_58, tailRank_111_58)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 1)
  | 0, _ => rank_eq_111_58.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (933660, 187050136, 67237352, 44377931780)
  | 1 => (212355, 27295059, 8828688, 4200461397)
  | _ => (933660, 187050136, 67237352, 44377931780)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 11) (b.u - 1)
  | 0, _ => groupStats_347_111_58.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_226_64_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 13 11 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 11 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 21431⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨360, 122, 59, 4100000, 21431⟩
private def bonds : List AQInterval := [⟨0, 306, 4, 1811783, 3597998, 181789392000, 179942413020, 0⟩, ⟨1, 177, 1, 3597999, 5601749, 166195024335, 166104666738, 0⟩]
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
  | 0 => (baseRank_111_58, tailRank_111_58)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_33, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_33)
  | _ => (baseRank_111_58, tailRank_111_58)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 1)
  | 0, _ => rank_eq_111_58.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (930468, 185942512, 67001676, 43993586252)
  | 1 => (211266, 27048945, 8782400, 4144839633)
  | _ => (930468, 185942512, 67001676, 43993586252)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 11) (b.u - 1)
  | 0, _ => groupStats_346_111_58.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_225_64_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 14 11 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 11 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 14454⟩
  | 1 => ⟨239, 75, 34, 3200000, 240925⟩
  | _ => ⟨384, 128, 62, 4200000, 14454⟩
private def bonds : List AQInterval := [⟨0, 328, 4, 1942854, 3721727, 393895780236, 391706900886, 0⟩, ⟨1, 214, 2, 3721728, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_117_61, tailRank_117_61)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_33, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_33)
  | _ => (baseRank_117_61, tailRank_117_61)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 1)
  | 0, _ => rank_eq_117_61.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1102710, 234660110, 83739290, 59177108560)
  | 1 => (210177, 26803920, 8736112, 4089709008)
  | _ => (1102710, 234660110, 83739290, 59177108560)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 11) (b.u - 1)
  | 0, _ => groupStats_369_117_61.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_224_64_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 15 11 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 11 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 71093⟩
  | 1 => ⟨239, 75, 34, 3200000, 240966⟩
  | _ => ⟨384, 128, 62, 4200000, 71093⟩
private def bonds : List AQInterval := [⟨0, 332, 4, 2073925, 3812301, 319555780236, 317373927786, 0⟩, ⟨1, 213, 2, 3812302, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_117_61, tailRank_117_61)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_33, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_33)
  | _ => (baseRank_117_61, tailRank_117_61)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 1)
  | 0, _ => rank_eq_117_61.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1099170, 233353850, 83463760, 58695098620)
  | 1 => (209088, 26559984, 8689824, 4035067344)
  | _ => (1099170, 233353850, 83463760, 58695098620)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 11) (b.u - 1)
  | 0, _ => groupStats_368_117_61.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_223_64_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 16 11 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 16 11 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 9811⟩
  | 1 => ⟨239, 75, 34, 3200000, 240917⟩
  | _ => ⟨384, 128, 62, 4200000, 9811⟩
private def bonds : List AQInterval := [⟨0, 327, 4, 2204996, 3776490, 217136397801, 215685799898, 0⟩, ⟨1, 215, 2, 3776491, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_117_61, tailRank_117_61)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_33, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_33)
  | _ => (baseRank_117_61, tailRank_117_61)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 1)
  | 0, _ => rank_eq_117_61.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1095630, 232051130, 83188230, 58215697660)
  | 1 => (207999, 26317137, 8643536, 3980912463)
  | _ => (1095630, 232051130, 83188230, 58215697660)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 11) (b.u - 1)
  | 0, _ => groupStats_367_117_61.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_222_64_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 17 11 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 11 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 47593⟩
  | 1 => ⟨239, 75, 34, 3200000, 240968⟩
  | _ => ⟨384, 128, 62, 4200000, 47593⟩
private def bonds : List AQInterval := [⟨0, 331, 4, 2336067, 3552114, 142796397801, 141352826798, 0⟩, ⟨1, 210, 2, 3552115, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_117_61, tailRank_117_61)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_33, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_33)
  | _ => (baseRank_117_61, tailRank_117_61)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 1)
  | 0, _ => rank_eq_117_61.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1092090, 230751950, 82912700, 57738898600)
  | 1 => (206910, 26075379, 8597248, 3927242187)
  | _ => (1092090, 230751950, 82912700, 57738898600)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 11) (b.u - 1)
  | 0, _ => groupStats_366_117_61.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_221_64_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 18 11 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 18 11 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 21441⟩
  | 1 => ⟨239, 75, 34, 3200000, 240963⟩
  | _ => ⟨384, 128, 62, 4200000, 21441⟩
private def bonds : List AQInterval := [⟨0, 331, 4, 2467138, 4063701, 96535780236, 94375008486, 0⟩, ⟨1, 216, 2, 4063702, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_117_61, tailRank_117_61)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_33, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_33)
  | _ => (baseRank_117_61, tailRank_117_61)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 1)
  | 0, _ => rank_eq_117_61.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1088550, 229456310, 82637170, 57264694360)
  | 1 => (205821, 25834710, 8550960, 3874054338)
  | _ => (1088550, 229456310, 82637170, 57264694360)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 11) (b.u - 1)
  | 0, _ => groupStats_365_117_61.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_220_64_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 19 11 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 19 11 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1574⟩
  | 1 => ⟨239, 75, 34, 3200000, 240993⟩
  | _ => ⟨239, 75, 34, 3200000, 1574⟩
private def bonds : List AQInterval := [⟨0, 207, 2, 2598209, 4196907, 54236385870, 54065247507, 0⟩, ⟨1, 216, 2, 4196908, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_33, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_33)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_33, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_33)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_33, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_33)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_33.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (204732, 25595130, 8504672, 3821346738)
  | 1 => (204732, 25595130, 8504672, 3821346738)
  | _ => (204732, 25595130, 8504672, 3821346738)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 11) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_219_64_33.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_219_64_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 20 11 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 11 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 240966⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 211, 2, 2729280, 4166501, 46066780171, 45894392846, 0⟩, ⟨1, 217, 2, 4166502, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_33, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_33)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_33, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_33)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_33, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_33)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_33.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (203643, 25356639, 8458384, 3769117209)
  | 1 => (203643, 25356639, 8458384, 3769117209)
  | _ => (203643, 25356639, 8458384, 3769117209)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 11) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_218_64_33.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_218_64_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 21 11 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 11 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 241033⟩
  | 2 => ⟨239, 75, 34, 3200000, 241229⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 211, 2, 2860351, 3741888, 39397804650, 39156562836, 0⟩, ⟨1, 209, 2, 3741889, 5310609, 0, 0, 0⟩, ⟨2, 217, 2, 5310610, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_33, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_33)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_33, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_33)
  | 2 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_33, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_33)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_33, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_33)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_33.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_33.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (202554, 25119237, 8412096, 3717363573)
  | 1 => (202554, 25119237, 8412096, 3717363573)
  | 2 => (202554, 25119237, 8412096, 3717363573)
  | _ => (202554, 25119237, 8412096, 3717363573)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 11) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_217_64_33.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_217_64_33.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_217_64_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 22 11 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 11 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 14384⟩
  | _ => ⟨239, 75, 34, 3200000, 14384⟩
private def bonds : List AQInterval := [⟨0, 215, 2, 2991422, 5601749, 28943404650, 28703459835, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_33, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_33)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_33, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (201465, 24882924, 8365808, 3666083652)
  | _ => (201465, 24882924, 8365808, 3666083652)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 11) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_216_64_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 23 11 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 11 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 2329⟩
  | _ => ⟨239, 75, 34, 3200000, 2329⟩
private def bonds : List AQInterval := [⟨0, 217, 2, 3122493, 5601749, 15199915210, 14961675447, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_33, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_33)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_33, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (200376, 24647700, 8319520, 3615275268)
  | _ => (200376, 24647700, 8319520, 3615275268)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 11) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_215_64_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 24 11 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 11 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 14396⟩
  | _ => ⟨239, 75, 34, 3200000, 14396⟩
private def bonds : List AQInterval := [⟨0, 208, 2, 3253564, 5601749, 4489206106, 4332273197, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_33, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_33)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_33, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (199287, 24413565, 8273232, 3564936243)
  | _ => (199287, 24413565, 8273232, 3564936243)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 11) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_214_64_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 25 11 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 11 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p25

namespace p26
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 2715⟩
  | _ => ⟨239, 75, 34, 3200000, 2715⟩
private def bonds : List AQInterval := [⟨0, 215, 2, 3384635, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_33, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_33)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_33, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (198198, 24180519, 8226944, 3515064399)
  | _ => (198198, 24180519, 8226944, 3515064399)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 26) (b.w - 11) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_213_64_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 26 11 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 26 11 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p26

namespace p27
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 3200000, 2353⟩
  | _ => ⟨274, 79, 36, 3200000, 2353⟩
private def bonds : List AQInterval := [⟨0, 242, 2, 3515706, 5601749, 55436266109, 55217433754, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_79_36, Koala7000.Anchor25QCert.RegularTail7040.tailRank_79_36)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_79_36, Koala7000.Anchor25QCert.RegularTail7040.tailRank_79_36)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_79_36.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_274_79_36.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_68_35, Koala7000.Anchor25QCert.RegularTail7040.tailRank_68_35)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_68_35, Koala7000.Anchor25QCert.RegularTail7040.tailRank_68_35)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_68_35.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (262150, 36707125, 11591790, 6166964825)
  | _ => (262150, 36707125, 11591790, 6166964825)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 27) (b.w - 11) (b.u - 1)
  | 0, _ => groupStats_247_68_35.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 27 11 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 27 11 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p27

namespace p28
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 6690⟩
  | _ => ⟨360, 122, 59, 4100000, 6690⟩
private def bonds : List AQInterval := [⟨0, 323, 3, 3646777, 5601749, 244833287080, 243891350588, 0⟩]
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
  | 0 => (baseRank_111_58, tailRank_111_58)
  | _ => (baseRank_111_58, tailRank_111_58)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 1)
  | 0, _ => rank_eq_111_58.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (885780, 170770936, 63702212, 38842110020)
  | _ => (885780, 170770936, 63702212, 38842110020)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 28) (b.w - 11) (b.u - 1)
  | 0, _ => groupStats_332_111_58.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 28 11 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 28 11 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p28

namespace p29
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 9797⟩
  | _ => ⟨360, 122, 59, 4100000, 9797⟩
private def bonds : List AQInterval := [⟨0, 322, 3, 3777848, 5601749, 171845132100, 170928135942, 0⟩]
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
  | 0 => (baseRank_111_58, tailRank_111_58)
  | _ => (baseRank_111_58, tailRank_111_58)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 1)
  | 0, _ => rank_eq_111_58.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (882588, 169711192, 63466536, 38490275012)
  | _ => (882588, 169711192, 63466536, 38490275012)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 29) (b.w - 11) (b.u - 1)
  | 0, _ => groupStats_331_111_58.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 29 11 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 29 11 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p29

namespace p30
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 21445⟩
  | _ => ⟨360, 122, 59, 4100000, 21445⟩
private def bonds : List AQInterval := [⟨0, 323, 3, 3908919, 5601749, 176035320811, 175113437186, 0⟩]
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
  | 0 => (baseRank_111_58, tailRank_111_58)
  | _ => (baseRank_111_58, tailRank_111_58)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 1)
  | 0, _ => rank_eq_111_58.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (879396, 168654640, 63230860, 38140556300)
  | _ => (879396, 168654640, 63230860, 38140556300)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 30) (b.w - 11) (b.u - 1)
  | 0, _ => groupStats_330_111_58.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 30 11 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 30 11 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p30

namespace p31
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 31931⟩
  | _ => ⟨360, 122, 59, 4100000, 31931⟩
private def bonds : List AQInterval := [⟨0, 324, 3, 4039990, 5601749, 113518543410, 112611685044, 0⟩]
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
  | 0 => (baseRank_111_58, tailRank_111_58)
  | _ => (baseRank_111_58, tailRank_111_58)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 1)
  | 0, _ => rank_eq_111_58.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (876204, 167601280, 62995184, 37792947500)
  | _ => (876204, 167601280, 62995184, 37792947500)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 31) (b.w - 11) (b.u - 1)
  | 0, _ => groupStats_329_111_58.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 31 11 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 31 11 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 71240⟩
  | _ => ⟨360, 122, 59, 4100000, 71240⟩
private def bonds : List AQInterval := [⟨0, 327, 3, 4171061, 5601749, 61169743410, 60267953940, 0⟩]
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
  | 0 => (baseRank_111_58, tailRank_111_58)
  | _ => (baseRank_111_58, tailRank_111_58)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 1)
  | 0, _ => rank_eq_111_58.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (873012, 166551112, 62759508, 37447442228)
  | _ => (873012, 166551112, 62759508, 37447442228)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 32) (b.w - 11) (b.u - 1)
  | 0, _ => groupStats_328_111_58.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 32 11 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 32 11 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p32

namespace p33
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 71235⟩
  | _ => ⟨360, 122, 59, 4100000, 71235⟩
private def bonds : List AQInterval := [⟨0, 330, 3, 4302132, 5601749, 8820943410, 7924222836, 0⟩]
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
  | 0 => (baseRank_111_58, tailRank_111_58)
  | _ => (baseRank_111_58, tailRank_111_58)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 1)
  | 0, _ => rank_eq_111_58.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (869820, 165504136, 62523832, 37104034100)
  | _ => (869820, 165504136, 62523832, 37104034100)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 33) (b.w - 11) (b.u - 1)
  | 0, _ => groupStats_327_111_58.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 33 11 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 33 11 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p33

namespace p34
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 106614⟩
  | _ => ⟨360, 122, 59, 4100000, 106614⟩
private def bonds : List AQInterval := [⟨0, 332, 3, 4433203, 5601749, 17894220811, 16987649873, 0⟩]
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
  | 0 => (baseRank_111_58, tailRank_111_58)
  | _ => (baseRank_111_58, tailRank_111_58)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 1)
  | 0, _ => rank_eq_111_58.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (866628, 164460352, 62288156, 36762716732)
  | _ => (866628, 164460352, 62288156, 36762716732)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 34) (b.w - 11) (b.u - 1)
  | 0, _ => groupStats_326_111_58.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 34 11 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 34 11 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p34

namespace p35
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 31933⟩
  | _ => ⟨360, 122, 59, 4100000, 31933⟩
private def bonds : List AQInterval := [⟨0, 332, 3, 4564274, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_111_58, tailRank_111_58)
  | _ => (baseRank_111_58, tailRank_111_58)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 1)
  | 0, _ => rank_eq_111_58.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (863436, 163419760, 62052480, 36423483740)
  | _ => (863436, 163419760, 62052480, 36423483740)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 35) (b.w - 11) (b.u - 1)
  | 0, _ => groupStats_325_111_58.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 35 11 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 35 11 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p35

namespace p36
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 47632⟩
  | _ => ⟨384, 128, 62, 4200000, 47632⟩
private def bonds : List AQInterval := [⟨0, 348, 3, 4695345, 5601749, 40082204540, 39048017952, 0⟩]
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
  | 0 => (baseRank_117_61, tailRank_117_61)
  | _ => (baseRank_117_61, tailRank_117_61)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 1)
  | 0, _ => rank_eq_117_61.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1028370, 207972050, 77953160, 49593369220)
  | _ => (1028370, 207972050, 77953160, 49593369220)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 36) (b.w - 11) (b.u - 1)
  | 0, _ => groupStats_348_117_61.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 36 11 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 36 11 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p36

namespace p37
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 9820⟩
  | _ => ⟨384, 128, 62, 4200000, 9820⟩
private def bonds : List AQInterval := [⟨0, 348, 3, 4826416, 5601749, 39607604540, 38573462813, 0⟩]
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
  | 0 => (baseRank_117_61, tailRank_117_61)
  | _ => (baseRank_117_61, tailRank_117_61)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 1)
  | 0, _ => rank_eq_117_61.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1024830, 206740130, 77677630, 49164661060)
  | _ => (1024830, 206740130, 77677630, 49164661060)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 37) (b.w - 11) (b.u - 1)
  | 0, _ => groupStats_347_117_61.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 37 11 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 37 11 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p37

namespace p38
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 14475⟩
  | _ => ⟨384, 128, 62, 4200000, 14475⟩
private def bonds : List AQInterval := [⟨0, 350, 3, 4957487, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_117_61, tailRank_117_61)
  | _ => (baseRank_117_61, tailRank_117_61)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 1)
  | 0, _ => rank_eq_117_61.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1021290, 205511750, 77402100, 48738413200)
  | _ => (1021290, 205511750, 77402100, 48738413200)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 38) (b.w - 11) (b.u - 1)
  | 0, _ => groupStats_346_117_61.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 38 11 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 38 11 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p38

namespace p39
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 271, 2, 5088558, 5601749, 42680846082, 42376245450, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_93_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_300_93_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_82_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_82_42)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_82_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_82_42)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_82_42.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (389844, 58607283, 20729723, 10454506083)
  | _ => (389844, 58607283, 20729723, 10454506083)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 39) (b.w - 11) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_261_82_42.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 39 11 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 39 11 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p39

namespace p40
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 272, 2, 5219629, 5601749, 23196050549, 22895640649, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_93_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_300_93_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_82_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_82_42)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_82_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_82_42)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_82_42.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (388080, 58146879, 20633578, 10334340639)
  | _ => (388080, 58146879, 20633578, 10334340639)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 40) (b.w - 11) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_260_82_42.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 40 11 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 40 11 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p40

namespace p41
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 273, 2, 5350700, 5601749, 25631246082, 25328760666, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_93_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_300_93_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_82_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_82_42)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_82_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_82_42)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_82_42.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (386316, 57688239, 20537433, 10215094239)
  | _ => (386316, 57688239, 20537433, 10215094239)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 41) (b.w - 11) (b.u - 1)
  | 0, _ => groupStats_259_82_42.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 41 11 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 41 11 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p41

theorem choose (d : Nat) (hd : 11 - 1 ≤ d) (hdHi : d ≤ 41)
    (hLive : lamStartExact d 11 2601 2900 ≤ 5601749) (hReg : Regular d 11 1) : HasBook d 11 1 := by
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
  | _ + 42 => omega

end R11H1

end Koala7000.Anchor25QCert.W11Regular7040

end BundlePiece5
