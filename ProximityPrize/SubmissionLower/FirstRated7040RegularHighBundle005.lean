import ProximityPrize.SubmissionLower.FirstRated7040RegularHighBundle004
import ProximityPrize.SubmissionLower.FirstRated7040HighRouteCacheBundle000
import ProximityPrize.SubmissionLower.FirstRated7040RegularHighCacheBundle000
import ProximityPrize.SubmissionLower.FirstRated7040RegularHighCacheBundle003
import ProximityPrize.SubmissionLower.FirstRated7040RegularHighCacheBundle004
import ProximityPrize.SubmissionLower.FirstRated7040RegularHighCacheBundle006
import ProximityPrize.SubmissionLower.FirstRated7040RegularHighCacheBundle008
import ProximityPrize.SubmissionLower.FirstRated7040RegularHighCacheBundle009
import ProximityPrize.SubmissionLower.FirstRated7040RegularHighCacheBundle010
import ProximityPrize.SubmissionLower.FirstRated7040RegularHighCacheBundle011
import ProximityPrize.SubmissionLower.FirstRated7040RegularHighCore
import ProximityPrize.SubmissionLower.FirstRated7040RegularTailCacheBundle002
import ProximityPrize.SubmissionLower.FirstRated7040TailLowCacheBundle000
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle001
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle002
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle004
import ProximityPrize.SubmissionLower.FirstRated7040RegularHighCacheBundle007
import ProximityPrize.SubmissionLower.FirstRated7040RegularTailCacheBundle004
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle003
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle005
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle000

section BundlePiece0

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularHigh7040

namespace R4H1

namespace p3
private def book : Nat → BankSpec
  | 0 => ⟨191, 55, 25, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨191, 55, 25, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 153, 6, 390109, 628961, 14956263225, 14741307972, 0⟩, ⟨1, 199, 8, 628962, 1023591, 18142424481, 17514692448, 0⟩, ⟨1, 176, 3, 1023592, 2197814, 273068987313, 272680578656, 0⟩, ⟨1, 258, 3, 2197815, 6093272, 0, 0, 0⟩]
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
  | 0 => (baseRank_51_24, tailRank_51_24)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | _ => (baseRank_51_24, tailRank_51_24)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => rank_eq_51_24.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (114450, 12176500, 3784700, 1557119550)
  | 1 => (267189, 36123113, 12279423, 5817447311)
  | _ => (114450, 12176500, 3784700, 1557119550)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 3) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_188_51_24.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_236_71_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 3 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 3 4 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p3

namespace p4
private def book : Nat → BankSpec
  | 0 => ⟨191, 55, 25, 3200000, 2246⟩
  | 1 => ⟨239, 75, 34, 3200000, 226108⟩
  | _ => ⟨191, 55, 25, 3200000, 2246⟩
private def bonds : List AQInterval := [⟨0, 162, 6, 521180, 1465594, 2328804478, 2012693228, 0⟩, ⟨1, 149, 2, 1465595, 6093272, 0, 0, 0⟩]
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
  | 0 => (baseRank_51_24, tailRank_51_24)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | _ => (baseRank_51_24, tailRank_51_24)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => rank_eq_51_24.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (113750, 12044900, 3761050, 1532378750)
  | 1 => (265863, 35810177, 12217016, 5743594415)
  | _ => (113750, 12044900, 3761050, 1532378750)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 4) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_187_51_24.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_235_71_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 4 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 4 4 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p4

namespace p5
private def book : Nat → BankSpec
  | 0 => ⟨377, 112, 54, 4100000, 13533⟩
  | 1 => ⟨239, 75, 34, 3200000, 2329⟩
  | _ => ⟨377, 112, 54, 4100000, 13533⟩
private def bonds : List AQInterval := [⟨0, 320, 11, 652251, 1538658, 330558536791, 327325434296, 0⟩, ⟨1, 184, 2, 1538659, 6093272, 285299504214, 285027755220, 0⟩]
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
  | 0 => (baseRank_108_53, tailRank_108_53)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | _ => (baseRank_108_53, tailRank_108_53)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => rank_eq_108_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (964656, 204709428, 67761243, 51864194844)
  | 1 => (264537, 35498567, 12154609, 5670366065)
  | _ => (964656, 204709428, 67761243, 51864194844)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 5) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_372_108_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_234_71_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 5 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 5 4 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p5

namespace p6
private def book : Nat → BankSpec
  | 0 => ⟨377, 112, 54, 4100000, 44544⟩
  | 1 => ⟨239, 75, 34, 3200000, 2329⟩
  | _ => ⟨377, 112, 54, 4100000, 44544⟩
private def bonds : List AQInterval := [⟨0, 321, 11, 783322, 1636426, 154078490325, 151002829296, 0⟩, ⟨1, 185, 2, 1636427, 6093272, 286665795362, 286393876863, 0⟩]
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
  | 0 => (baseRank_108_53, tailRank_108_53)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | _ => (baseRank_108_53, tailRank_108_53)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => rank_eq_108_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (961632, 203584500, 67544046, 51445721628)
  | 1 => (263211, 35188283, 12092202, 5597759609)
  | _ => (961632, 203584500, 67544046, 51445721628)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 6) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_371_108_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_233_71_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 6 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 6 4 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p6

namespace p7
private def book : Nat → BankSpec
  | 0 => ⟨377, 112, 54, 4100000, 66556⟩
  | 1 => ⟨239, 75, 34, 3200000, 2342⟩
  | _ => ⟨377, 112, 54, 4100000, 66556⟩
private def bonds : List AQInterval := [⟨0, 332, 11, 914393, 1738584, 5297690325, 2236435632, 0⟩, ⟨1, 157, 1, 1738585, 6093272, 354307037565, 354198594633, 0⟩]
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
  | 0 => (baseRank_108_53, tailRank_108_53)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | _ => (baseRank_108_53, tailRank_108_53)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => rank_eq_108_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (958608, 202462596, 67326849, 51029495244)
  | 1 => (261885, 34879325, 12029795, 5525772395)
  | _ => (958608, 202462596, 67326849, 51029495244)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 7) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_370_108_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_232_71_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 7 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 7 4 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p7

namespace p8
private def book : Nat → BankSpec
  | 0 => ⟨309, 84, 41, 3200000, 2393⟩
  | 1 => ⟨239, 75, 34, 3200000, 67153⟩
  | _ => ⟨309, 84, 41, 3200000, 2393⟩
private def bonds : List AQInterval := [⟨0, 275, 8, 1045464, 1721491, 5391237888, 3817610082, 0⟩, ⟨1, 153, 1, 1721492, 6093272, 339177443445, 339073211889, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_84_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_84_41)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_84_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_84_41)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_84_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (495264, 86634086, 27077120, 18194899954)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (495264, 86634086, 27077120, 18194899954)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_309_84_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_80_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_80_40)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_80_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_80_40)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_80_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (440422, 74856611, 22946880, 15303909731)
  | 1 => (260559, 34571693, 11967388, 5454401771)
  | _ => (440422, 74856611, 22946880, 15303909731)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 8) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_301_80_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_231_71_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 8 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 8 4 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p8

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨377, 112, 54, 4100000, 2089⟩
  | 1 => ⟨239, 75, 34, 3200000, 225834⟩
  | 2 => ⟨239, 75, 34, 3200000, 225853⟩
  | _ => ⟨377, 112, 54, 4100000, 2089⟩
private def bonds : List AQInterval := [⟨0, 347, 10, 1176535, 1706112, 119955551100, 115795721580, 0⟩, ⟨1, 185, 4, 1706113, 3585889, 104879353200, 104609561925, 0⟩, ⟨2, 206, 3, 3585890, 6093272, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 9 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 9 4 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 9204⟩
  | 1 => ⟨239, 75, 34, 3200000, 150761⟩
  | 2 => ⟨239, 75, 34, 3200000, 225959⟩
  | _ => ⟨384, 129, 62, 4200000, 9204⟩
private def bonds : List AQInterval := [⟨0, 366, 11, 1307606, 1849458, 26290073277, 22187878232, 0⟩, ⟨1, 170, 3, 1849459, 3857644, 146101952385, 145906123401, 0⟩, ⟨2, 205, 3, 3857645, 6093272, 0, 0, 0⟩]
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
  | 0 => (1259375, 273504010, 102003020, 70068634740)
  | 1 => (257907, 33960407, 11842574, 5313499685)
  | 2 => (257907, 33960407, 11842574, 5313499685)
  | _ => (1259375, 273504010, 102003020, 70068634740)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_374_125_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_229_71_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_229_71_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 10 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 4 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨377, 122, 59, 4100000, 2099⟩
  | 1 => ⟨239, 75, 34, 3200000, 100681⟩
  | 2 => ⟨239, 75, 34, 3200000, 226031⟩
  | _ => ⟨377, 122, 59, 4100000, 2099⟩
private def bonds : List AQInterval := [⟨0, 360, 10, 1438677, 1979814, 0, 0, 0⟩, ⟨1, 164, 3, 1979815, 4077911, 103381992075, 103207219971, 0⟩, ⟨2, 205, 3, 4077912, 6093272, 0, 0, 0⟩]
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
  | 0 => (1108492, 234474850, 84848136, 58691923358)
  | 1 => (256581, 33656753, 11780167, 5243962919)
  | 2 => (256581, 33656753, 11780167, 5243962919)
  | _ => (1108492, 234474850, 84848136, 58691923358)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_366_118_58.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_228_71_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_228_71_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 11 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 4 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 3089⟩
  | 1 => ⟨239, 75, 34, 3200000, 225836⟩
  | 2 => ⟨239, 75, 34, 3200000, 225968⟩
  | _ => ⟨384, 129, 62, 4200000, 3089⟩
private def bonds : List AQInterval := [⟨0, 366, 10, 1569748, 2023727, 143815269780, 138350777175, 0⟩, ⟨1, 192, 4, 2023728, 4004553, 60047359080, 59785464135, 0⟩, ⟨2, 207, 3, 4004554, 6093272, 0, 0, 0⟩]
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
  | 0 => (1251315, 270493600, 101332862, 68944244590)
  | 1 => (255255, 33354425, 11717760, 5175032135)
  | 2 => (255255, 33354425, 11717760, 5175032135)
  | _ => (1251315, 270493600, 101332862, 68944244590)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_372_125_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_227_71_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_227_71_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 12 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 4 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 2082⟩
  | 1 => ⟨239, 75, 34, 3200000, 67252⟩
  | 2 => ⟨239, 75, 34, 3200000, 226364⟩
  | _ => ⟨360, 122, 59, 4100000, 2082⟩
private def bonds : List AQInterval := [⟨0, 355, 9, 1700819, 2314735, 113685795209, 110814484372, 0⟩, ⟨1, 152, 2, 2314736, 5350246, 165282935400, 165157383753, 0⟩, ⟨2, 209, 3, 5350247, 6093272, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 13 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 4 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 4379⟩
  | 1 => ⟨239, 75, 34, 3200000, 2389⟩
  | _ => ⟨384, 129, 62, 4200000, 4379⟩
private def bonds : List AQInterval := [⟨0, 366, 9, 1831890, 2722383, 80674002699, 77491447832, 0⟩, ⟨1, 193, 2, 2722384, 6093272, 243350032500, 243173944341, 0⟩]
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
  | 0 => (1243255, 267499310, 100662704, 67831863840)
  | 1 => (252603, 32753747, 11592946, 5038977905)
  | _ => (1243255, 267499310, 100662704, 67831863840)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_370_125_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_225_71_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 14 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 4 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 6314⟩
  | 1 => ⟨239, 75, 34, 3200000, 100324⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 6314⟩
private def bonds : List AQInterval := [⟨0, 370, 9, 1962961, 2413099, 105903250917, 102658053817, 0⟩, ⟨1, 240, 5, 2413100, 3237055, 0, 0, 0⟩, ⟨2, 210, 2, 3237056, 6093272, 242089200286, 241900479587, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 15 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 4 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 29955⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 225346⟩
  | _ => ⟨384, 129, 62, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 372, 8, 2094032, 2254374, 358475205669, 355505771121, 0⟩, ⟨1, 232, 5, 2254375, 2912932, 0, 0, 0⟩, ⟨2, 215, 3, 2912933, 4287269, 121519433319, 121279384887, 0⟩, ⟨3, 268, 4, 4287270, 6093272, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 4 book 2901 3100 6093272 (384, 129, 62, 4200000) 16 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 16 4 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨223, 83, 38, 3200000, 67018⟩
  | 1 => ⟨239, 75, 34, 3200000, 226349⟩
  | _ => ⟨223, 83, 38, 3200000, 67018⟩
private def bonds : List AQInterval := [⟨0, 228, 5, 2225103, 3658181, 0, 0, 0⟩, ⟨1, 161, 2, 3658182, 6093272, 43513355980, 43411081634, 0⟩]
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
  | 0 => (baseRank_79_37, tailRank_79_37)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | _ => (baseRank_79_37, tailRank_79_37)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => rank_eq_79_37.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (273695, 33371999, 13895403, 4746321467)
  | 1 => (248625, 31862675, 11405725, 4839375125)
  | _ => (273695, 33371999, 13895403, 4746321467)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_206_79_37.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_222_71_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 17 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 4 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 66618⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 225399⟩
  | _ => ⟨384, 129, 62, 4200000, 66618⟩
private def bonds : List AQInterval := [⟨0, 374, 8, 2356174, 3039490, 0, 0, 0⟩, ⟨1, 240, 4, 3039491, 4208699, 0, 0, 0⟩, ⟨2, 240, 3, 4208700, 6093272, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 18 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 18 4 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 29926⟩
  | 1 => ⟨239, 75, 34, 3200000, 225731⟩
  | 2 => ⟨239, 75, 34, 3200000, 225750⟩
  | _ => ⟨305, 100, 47, 3200000, 29926⟩
private def bonds : List AQInterval := [⟨0, 298, 6, 2487245, 3029080, 38541395886, 37502780763, 0⟩, ⟨1, 203, 3, 3029081, 4094677, 87177086235, 86962306059, 0⟩, ⟨2, 197, 2, 4094678, 6093272, 121026861900, 120877621263, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_96_46, Koala7000.Anchor25QCert.UpperLow7040.tailRank_96_46)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_96_46, Koala7000.Anchor25QCert.UpperLow7040.tailRank_96_46)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_96_46.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (572883, 95191262, 35580551, 18658438162)
  | 1 => (245973, 31275257, 11280911, 4709261375)
  | 2 => (245973, 31275257, 11280911, 4709261375)
  | _ => (572883, 95191262, 35580551, 18658438162)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_286_96_46.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_220_71_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_220_71_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 19 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 19 4 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 44681⟩
  | 1 => ⟨239, 75, 34, 3200000, 225694⟩
  | 2 => ⟨239, 75, 34, 3200000, 225788⟩
  | _ => ⟨305, 100, 47, 3200000, 44681⟩
private def bonds : List AQInterval := [⟨0, 304, 6, 2618316, 3214018, 0, 0, 0⟩, ⟨1, 208, 3, 3214019, 4363648, 75925877415, 75708991551, 0⟩, ⟨2, 198, 2, 4363649, 6093272, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_96_46, Koala7000.Anchor25QCert.UpperLow7040.tailRank_96_46)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_96_46, Koala7000.Anchor25QCert.UpperLow7040.tailRank_96_46)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_96_46.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (570486, 94505720, 35427660, 18462373150)
  | 1 => (244647, 30983537, 11218504, 4645082975)
  | 2 => (244647, 30983537, 11218504, 4645082975)
  | _ => (570486, 94505720, 35427660, 18462373150)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_285_96_46.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_219_71_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_219_71_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 20 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 4 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨223, 83, 38, 3200000, 150517⟩
  | 1 => ⟨239, 75, 34, 3200000, 225695⟩
  | 2 => ⟨239, 75, 34, 3200000, 225779⟩
  | _ => ⟨223, 83, 38, 3200000, 150517⟩
private def bonds : List AQInterval := [⟨0, 219, 4, 2749387, 3277873, 13375168994, 13043600152, 0⟩, ⟨1, 209, 3, 3277874, 4411226, 53231486235, 53020917435, 0⟩, ⟨2, 199, 2, 4411227, 6093272, 88924467780, 88781544207, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_83_38, Koala7000.Anchor25QCert.HighRoute7040.tailRank_83_38)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_83_38, Koala7000.Anchor25QCert.HighRoute7040.tailRank_83_38)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_83_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (327405, 43027595, 17461470, 6612745295)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (327405, 43027595, 17461470, 6612745295)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_223_83_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_79_37, tailRank_79_37)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | _ => (baseRank_79_37, tailRank_79_37)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => rank_eq_79_37.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (267159, 32035387, 13552871, 4472976143)
  | 1 => (243321, 30693143, 11156097, 4581486689)
  | 2 => (243321, 30693143, 11156097, 4581486689)
  | _ => (267159, 32035387, 13552871, 4472976143)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_202_79_37.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_218_71_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_218_71_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 21 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 4 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 66671⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 150538⟩
  | _ => ⟨384, 129, 62, 4200000, 66671⟩
private def bonds : List AQInterval := [⟨0, 372, 7, 2880458, 3671852, 0, 0, 0⟩, ⟨1, 230, 3, 3671853, 5175170, 37594033737, 37234838691, 0⟩, ⟨2, 272, 4, 5175171, 6093272, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 22 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 4 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 44763⟩
  | 2 => ⟨239, 75, 34, 3200000, 225528⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 238, 4, 3011529, 3606637, 15413606392, 15096631667, 0⟩, ⟨1, 253, 4, 3606638, 4846853, 0, 0, 0⟩, ⟨2, 244, 3, 4846854, 6093272, 0, 0, 0⟩]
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
  | 0 => (240669, 30116333, 11031283, 4456029851)
  | 1 => (240669, 30116333, 11031283, 4456029851)
  | 2 => (240669, 30116333, 11031283, 4456029851)
  | _ => (240669, 30116333, 11031283, 4456029851)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_216_71_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_216_71_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_216_71_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 23 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 4 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 241, 4, 3142600, 3826028, 0, 0, 0⟩, ⟨0, 227, 3, 3826029, 5146272, 0, 0, 0⟩, ⟨0, 263, 3, 5146273, 6093272, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 24 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 4 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 99777⟩
  | 1 => ⟨239, 75, 34, 3200000, 225515⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 99777⟩
private def bonds : List AQInterval := [⟨0, 366, 6, 3273671, 3913200, 55208290540, 53254015958, 0⟩, ⟨1, 229, 3, 3913201, 5239353, 33781837726, 33554423819, 0⟩, ⟨2, 264, 3, 5239354, 6093272, 0, 0, 0⟩]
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
  | 0 => (1198925, 251318860, 96976835, 61925556290)
  | 1 => (238017, 29544827, 10906469, 4332869645)
  | 2 => (238017, 29544827, 10906469, 4332869645)
  | _ => (1198925, 251318860, 96976835, 61925556290)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_359_125_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_214_71_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_214_71_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 25 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 4 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p25

namespace p26
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 66862⟩
  | 1 => ⟨239, 75, 34, 3200000, 225722⟩
  | _ => ⟨305, 100, 47, 3200000, 66862⟩
private def bonds : List AQInterval := [⟨0, 304, 5, 3404742, 4411735, 0, 0, 0⟩, ⟨1, 202, 2, 4411736, 6093272, 98889258960, 98741597589, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_96_46, Koala7000.Anchor25QCert.UpperLow7040.tailRank_96_46)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_96_46, Koala7000.Anchor25QCert.UpperLow7040.tailRank_96_46)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_96_46.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (556104, 90442805, 34510314, 17314557715)
  | 1 => (236691, 29261063, 10844062, 4272144149)
  | _ => (556104, 90442805, 34510314, 17314557715)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 26) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_279_96_46.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_213_71_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 26 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 26 4 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p26

namespace p27
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 29925⟩
  | 1 => ⟨239, 75, 34, 3200000, 225744⟩
  | _ => ⟨305, 100, 47, 3200000, 29925⟩
private def bonds : List AQInterval := [⟨0, 294, 4, 3535813, 4606760, 188087874164, 187379382406, 0⟩, ⟨1, 203, 2, 4606761, 6093272, 82838061900, 82693559061, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_96_46, Koala7000.Anchor25QCert.UpperLow7040.tailRank_96_46)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_96_46, Koala7000.Anchor25QCert.UpperLow7040.tailRank_96_46)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_96_46.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (553707, 89774042, 34357423, 17127972838)
  | 1 => (235365, 28978625, 10781655, 4211984855)
  | _ => (553707, 89774042, 34357423, 17127972838)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 27) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_278_96_46.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_212_71_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 27 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 27 4 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p27

namespace p28
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 29948⟩
  | 1 => ⟨239, 75, 34, 3200000, 225414⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 29948⟩
private def bonds : List AQInterval := [⟨0, 349, 5, 3666884, 4373747, 236750090850, 235175779410, 0⟩, ⟨1, 242, 3, 4373748, 6004938, 0, 0, 0⟩, ⟨2, 270, 3, 6004939, 6093272, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 28 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 28 4 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p28

namespace p29
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 229, 3, 3797955, 4681078, 33663437726, 33436038508, 0⟩, ⟨0, 250, 3, 4681079, 6093272, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 29 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 29 4 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p29

namespace p30
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 225453⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 235, 3, 3929026, 4913177, 49820211349, 49580336009, 0⟩, ⟨1, 249, 3, 4913178, 6093272, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 30 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 30 4 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p30

namespace p31
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 225493⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 239, 3, 4060097, 5098517, 35461806975, 35221976496, 0⟩, ⟨1, 250, 3, 5098518, 6093272, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 31 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 31 4 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 225542⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 243, 3, 4191168, 5248450, 21074602610, 20834824138, 0⟩, ⟨1, 250, 3, 5248451, 6093272, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 32 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 32 4 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p32

namespace p33
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 225565⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 248, 3, 4322239, 5380064, 9183393911, 8941637188, 0⟩, ⟨1, 251, 3, 5380065, 6093272, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 33 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 33 4 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p33

namespace p34
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 225575⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 251, 3, 4453310, 5410826, 15708180955, 15460471217, 0⟩, ⟨1, 251, 3, 5410827, 6093272, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 34 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 34 4 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p34

namespace p35
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 225536⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 253, 3, 4584381, 5351318, 0, 0, 0⟩, ⟨1, 252, 3, 5351319, 6093272, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 35 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 35 4 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p35

namespace p36
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 13492⟩
  | 1 => ⟨239, 75, 34, 3200000, 67074⟩
  | _ => ⟨239, 75, 34, 3200000, 13492⟩
private def bonds : List AQInterval := [⟨0, 243, 3, 4715452, 5708524, 0, 0, 0⟩, ⟨1, 253, 3, 5708525, 6093272, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 36 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 36 4 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p36

namespace p37
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 66846⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 66846⟩
private def bonds : List AQInterval := [⟨0, 337, 4, 4846523, 6035320, 0, 0, 0⟩, ⟨1, 241, 2, 6035321, 6093272, 53903597386, 53737072163, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 37 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 37 4 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p37

namespace p38
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 218, 2, 4977594, 6093272, 93737229560, 93578535559, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 38 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 38 4 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p38

namespace p39
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 222, 2, 5108665, 6093272, 87449223681, 87288975822, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 39 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 39 4 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p39

namespace p40
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 226, 2, 5239736, 6093272, 81068417809, 80906630384, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 40 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 40 4 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p40

namespace p41
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 230, 2, 5370807, 6093272, 93065206106, 92897284237, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 41 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 41 4 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p41

namespace p42
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 231, 2, 5501878, 6093272, 77330809025, 77165998048, 0⟩]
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
  | 0, _ => groupStats_197_71_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 42 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 42 4 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p42

namespace p43
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 238, 2, 5632949, 6093272, 79285994494, 79115172143, 0⟩]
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
  | 0, _ => groupStats_196_71_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 43 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 43 4 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p43

namespace p44
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 239, 2, 5764020, 6093272, 63689197386, 63521458137, 0⟩]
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
  | 0, _ => groupStats_195_71_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 44 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 44 4 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p44

theorem choose (d : Nat) (hd : 4 - 1 ≤ d) (hdHi : d ≤ 44)
    (hLive : lamStartExact d 4 2901 3100 ≤ 6093272) (hReg : Regular d 4 1) : HasBook d 4 1 := by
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

end R4H1

end Koala7000.Anchor25QCert.RegularHigh7040

end BundlePiece0

section BundlePiece1

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularHigh7040

namespace R4H2

namespace p2
private def book : Nat → BankSpec
  | 0 => ⟨191, 55, 25, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 225468⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨191, 55, 25, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 149, 6, 259038, 695711, 18949604478, 18631431210, 0⟩, ⟨1, 197, 8, 695712, 1181438, 0, 0, 0⟩, ⟨2, 186, 2, 1181439, 6093272, 0, 0, 0⟩]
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
  | 0 => (baseRank_51_23, tailRank_51_23)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (baseRank_51_23, tailRank_51_23)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => rank_eq_51_23.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (114492, 12238232, 3775784, 1573071940)
  | 1 => (267300, 36271840, 12258620, 5865220900)
  | 2 => (267300, 36271840, 12258620, 5865220900)
  | _ => (114492, 12238232, 3775784, 1573071940)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 2) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_189_51_23.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_237_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_237_71_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 2 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 2 4 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p2

namespace p3
private def book : Nat → BankSpec
  | 0 => ⟨191, 55, 25, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 225425⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨191, 55, 25, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 159, 6, 390109, 824785, 3359204478, 3042965394, 0⟩, ⟨1, 205, 8, 824786, 1314821, 0, 0, 0⟩, ⟨2, 188, 2, 1314822, 6093272, 0, 0, 0⟩]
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
  | 0 => (baseRank_51_23, tailRank_51_23)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (baseRank_51_23, tailRank_51_23)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => rank_eq_51_23.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (113796, 12106688, 3752332, 1548210124)
  | 1 => (265980, 35959000, 12196624, 5791077820)
  | 2 => (265980, 35959000, 12196624, 5791077820)
  | _ => (113796, 12106688, 3752332, 1548210124)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 3) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_188_51_23.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_236_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_236_71_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 3 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 3 4 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p3

namespace p4
private def book : Nat → BankSpec
  | 0 => ⟨377, 112, 54, 4100000, 149035⟩
  | 1 => ⟨239, 75, 34, 3200000, 225441⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨377, 112, 54, 4100000, 149035⟩
private def bonds : List AQInterval := [⟨0, 319, 12, 521180, 990322, 117575461320, 112586219400, 0⟩, ⟨1, 206, 7, 990323, 1533701, 0, 0, 0⟩, ⟨2, 189, 2, 1533702, 6093272, 0, 0, 0⟩]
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
  | 0 => (966720, 205632421, 67875722, 52232970167)
  | 1 => (264660, 35647480, 12134628, 5717559100)
  | 2 => (264660, 35647480, 12134628, 5717559100)
  | _ => (966720, 205632421, 67875722, 52232970167)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 4) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_373_108_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_235_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_235_71_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 4 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 4 4 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p4

namespace p5
private def book : Nat → BankSpec
  | 0 => ⟨377, 112, 54, 4100000, 29851⟩
  | 1 => ⟨239, 75, 34, 3200000, 2329⟩
  | _ => ⟨377, 112, 54, 4100000, 29851⟩
private def bonds : List AQInterval := [⟨0, 316, 11, 652251, 1555492, 286659977618, 283487034121, 0⟩, ⟨1, 184, 2, 1555493, 6093272, 274098759725, 273828400324, 0⟩]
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
  | 0 => (baseRank_108_52, tailRank_108_52)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (baseRank_108_52, tailRank_108_52)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => rank_eq_108_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (963699, 204505588, 67658846, 51812661458)
  | 1 => (263340, 35337280, 12072632, 5644662100)
  | _ => (963699, 204505588, 67658846, 51812661458)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 5) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_372_108_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_234_71_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 5 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 5 4 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p5

namespace p6
private def book : Nat → BankSpec
  | 0 => ⟨377, 112, 54, 4100000, 44544⟩
  | 1 => ⟨239, 75, 34, 3200000, 2329⟩
  | _ => ⟨377, 112, 54, 4100000, 44544⟩
private def bonds : List AQInterval := [⟨0, 321, 11, 783322, 1633958, 122565890325, 119493280638, 0⟩, ⟨1, 185, 2, 1633959, 6093272, 276932797789, 276662086790, 0⟩]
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
  | 0 => (baseRank_108_52, tailRank_108_52)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (baseRank_108_52, tailRank_108_52)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => rank_eq_108_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (960678, 203381776, 67441970, 51394603394)
  | 1 => (262020, 35028400, 12010636, 5572384180)
  | _ => (960678, 203381776, 67441970, 51394603394)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 6) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_371_108_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_233_71_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 6 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 6 4 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p6

namespace p7
private def book : Nat → BankSpec
  | 0 => ⟨377, 112, 54, 4100000, 9188⟩
  | 1 => ⟨239, 75, 34, 3200000, 2342⟩
  | _ => ⟨377, 112, 54, 4100000, 9188⟩
private def bonds : List AQInterval := [⟨0, 332, 11, 914393, 1738584, 0, 0, 0⟩, ⟨1, 157, 1, 1738585, 6093272, 350351837565, 350243885325, 0⟩]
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
  | 0 => (baseRank_108_52, tailRank_108_52)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (baseRank_108_52, tailRank_108_52)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => rank_eq_108_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (957657, 202260985, 67225094, 50978789933)
  | 1 => (260700, 34720840, 11948640, 5500722700)
  | _ => (957657, 202260985, 67225094, 50978789933)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 7) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_370_108_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_232_71_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 7 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 7 4 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p7

namespace p8
private def book : Nat → BankSpec
  | 0 => ⟨334, 99, 47, 4100000, 2033⟩
  | 1 => ⟨239, 75, 34, 3200000, 225822⟩
  | 2 => ⟨239, 75, 34, 3200000, 225819⟩
  | _ => ⟨334, 99, 47, 4100000, 2033⟩
private def bonds : List AQInterval := [⟨0, 300, 9, 1045464, 1587850, 83067663192, 80464506402, 0⟩, ⟨1, 183, 4, 1587851, 3480445, 120767341440, 120490910340, 0⟩, ⟨2, 206, 3, 3480446, 6093272, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 8 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 8 4 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p8

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨377, 112, 54, 4100000, 2089⟩
  | 1 => ⟨239, 75, 34, 3200000, 225834⟩
  | 2 => ⟨239, 75, 34, 3200000, 225824⟩
  | _ => ⟨377, 112, 54, 4100000, 2089⟩
private def bonds : List AQInterval := [⟨0, 347, 10, 1176535, 1706344, 77336051100, 73180348395, 0⟩, ⟨1, 185, 4, 1706345, 3615997, 95039353200, 94770782700, 0⟩, ⟨2, 208, 3, 3615998, 6093272, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 9 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 9 4 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨346, 104, 50, 4100000, 2050⟩
  | 1 => ⟨239, 75, 34, 3200000, 150750⟩
  | 2 => ⟨239, 75, 34, 3200000, 225934⟩
  | _ => ⟨346, 104, 50, 4100000, 2050⟩
private def bonds : List AQInterval := [⟨0, 323, 9, 1307606, 1857329, 21929851835, 19883906380, 0⟩, ⟨1, 171, 3, 1857330, 3898966, 141743547975, 141546508935, 0⟩, ⟨2, 207, 3, 3898967, 6093272, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 10 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 4 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨377, 122, 59, 4100000, 9195⟩
  | 1 => ⟨384, 129, 62, 4200000, 6317⟩
  | 2 => ⟨239, 75, 34, 3200000, 2335⟩
  | _ => ⟨377, 122, 59, 4100000, 9195⟩
private def bonds : List AQInterval := [⟨0, 360, 10, 1438677, 1596591, 0, 0, 0⟩, ⟨1, 344, 9, 1596592, 2462155, 358373955345, 355225751697, 0⟩, ⟨2, 191, 2, 2462156, 6093272, 268799626620, 268618046760, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_59, tailRank_122_59)
  | 1 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_122_59, tailRank_122_59)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1217280, 265353280, 96292930, 68426512960)
  | 1 => (1373022, 306366690, 114703302, 80603311488)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1217280, 265353280, 96292930, 68426512960)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_377_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_118_57, tailRank_118_57)
  | 1 => (baseRank_125_60, tailRank_125_60)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (baseRank_118_57, tailRank_118_57)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => rank_eq_118_57.symm
  | 1, _ => rank_eq_125_60.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1107568, 234278501, 84740030, 58642894649)
  | 1 => (1254099, 271725476, 101514065, 69435780524)
  | 2 => (255420, 33503800, 11700656, 5220188380)
  | _ => (1107568, 234278501, 84740030, 58642894649)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_366_118_57.symm
  | 1, _ => groupStats_373_125_60.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_228_71_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 11 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 4 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 3089⟩
  | 1 => ⟨239, 75, 34, 3200000, 225835⟩
  | 2 => ⟨239, 75, 34, 3200000, 225953⟩
  | _ => ⟨384, 129, 62, 4200000, 3089⟩
private def bonds : List AQInterval := [⟨0, 366, 10, 1569748, 2022642, 86434869780, 80975800989, 0⟩, ⟨1, 192, 4, 2022643, 4017903, 50495359080, 50234649180, 0⟩, ⟨2, 208, 3, 4017904, 6093272, 0, 0, 0⟩]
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
  | 0 => (1250073, 270223778, 101179480, 68875647170)
  | 1 => (254100, 33202840, 11638660, 5151569500)
  | 2 => (254100, 33202840, 11638660, 5151569500)
  | _ => (1250073, 270223778, 101179480, 68875647170)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_372_125_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_227_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_227_71_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 12 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 4 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 2082⟩
  | 1 => ⟨239, 75, 34, 3200000, 100645⟩
  | 2 => ⟨239, 75, 34, 3200000, 226342⟩
  | _ => ⟨360, 122, 59, 4100000, 2082⟩
private def bonds : List AQInterval := [⟨0, 355, 9, 1700819, 2314667, 88901295209, 86032384237, 0⟩, ⟨1, 161, 2, 2314668, 5340946, 190079708940, 189940576320, 0⟩, ⟨2, 210, 3, 5340947, 6093272, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 13 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 4 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 4379⟩
  | 1 => ⟨239, 75, 34, 3200000, 2389⟩
  | _ => ⟨384, 129, 62, 4200000, 4379⟩
private def bonds : List AQInterval := [⟨0, 365, 9, 1831890, 2729719, 40194440787, 37030833142, 0⟩, ⟨1, 192, 2, 2729720, 6093272, 233663635440, 233489916180, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 14 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 4 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 13565⟩
  | 1 => ⟨239, 75, 34, 3200000, 225558⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 13565⟩
private def bonds : List AQInterval := [⟨0, 371, 9, 1962961, 2426652, 78426813129, 75169211367, 0⟩, ⟨1, 229, 5, 2426653, 3281173, 0, 0, 0⟩, ⟨2, 210, 2, 3281174, 6093272, 235206000286, 235018133534, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 15 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 4 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨223, 83, 38, 3200000, 2306⟩
  | 1 => ⟨239, 75, 34, 3200000, 225960⟩
  | _ => ⟨223, 83, 38, 3200000, 2306⟩
private def bonds : List AQInterval := [⟨0, 225, 5, 2094032, 3283858, 20274072094, 19823778020, 0⟩, ⟨1, 177, 2, 3283859, 6093272, 127103697180, 126967708800, 0⟩]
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
  | 0, _ => groupStats_207_79_36.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_223_71_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 16 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 16 4 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 3091⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 225282⟩
  | _ => ⟨384, 129, 62, 4200000, 3091⟩
private def bonds : List AQInterval := [⟨0, 365, 8, 2225103, 2770684, 57449112069, 54709172502, 0⟩, ⟨1, 235, 4, 2770685, 3785631, 28575200579, 28254285232, 0⟩, ⟨2, 239, 3, 3785632, 6093272, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 17 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 4 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 20084⟩
  | 1 => ⟨239, 75, 34, 3200000, 225732⟩
  | 2 => ⟨239, 75, 34, 3200000, 225698⟩
  | _ => ⟨305, 100, 47, 3200000, 20084⟩
private def bonds : List AQInterval := [⟨0, 294, 6, 2356174, 2853450, 7088657552, 6078425944, 0⟩, ⟨1, 200, 3, 2853451, 3853257, 96239486235, 96023581755, 0⟩, ⟨2, 197, 2, 3853258, 6093272, 134783656020, 134630374320, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_96_45, Koala7000.Anchor25QCert.UpperLow7040.tailRank_96_45)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_96_45, Koala7000.Anchor25QCert.UpperLow7040.tailRank_96_45)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_96_45.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (574080, 95678206, 35620652, 18816449730)
  | 1 => (246180, 31424800, 11266684, 4752376420)
  | 2 => (246180, 31424800, 11266684, 4752376420)
  | _ => (574080, 95678206, 35620652, 18816449730)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_287_96_45.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_221_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_221_71_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 18 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 18 4 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 44680⟩
  | 1 => ⟨239, 75, 34, 3200000, 225703⟩
  | 2 => ⟨239, 75, 34, 3200000, 225749⟩
  | _ => ⟨305, 100, 47, 3200000, 44680⟩
private def bonds : List AQInterval := [⟨0, 300, 6, 2487245, 3063766, 28122165207, 27072663153, 0⟩, ⟨1, 205, 3, 3063767, 4179310, 59663490645, 59453874645, 0⟩, ⟨2, 198, 2, 4179311, 6093272, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_96_45, Koala7000.Anchor25QCert.UpperLow7040.tailRank_96_45)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_96_45, Koala7000.Anchor25QCert.UpperLow7040.tailRank_96_45)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_96_45.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571688, 94991702, 35468231, 18619423082)
  | 1 => (244860, 31133080, 11204688, 4687906300)
  | 2 => (244860, 31133080, 11204688, 4687906300)
  | _ => (571688, 94991702, 35468231, 18619423082)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_286_96_45.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_220_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_220_71_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 19 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 19 4 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 29922⟩
  | 1 => ⟨239, 75, 34, 3200000, 225708⟩
  | 2 => ⟨239, 75, 34, 3200000, 225744⟩
  | _ => ⟨305, 100, 47, 3200000, 29922⟩
private def bonds : List AQInterval := [⟨0, 304, 6, 2618316, 3137348, 0, 0, 0⟩, ⟨1, 206, 3, 3137349, 4246335, 62447486235, 62235774075, 0⟩, ⟨2, 199, 2, 4246336, 6093272, 102911661900, 102764668680, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_96_45, Koala7000.Anchor25QCert.UpperLow7040.tailRank_96_45)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_96_45, Koala7000.Anchor25QCert.UpperLow7040.tailRank_96_45)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_96_45.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (569296, 94307590, 35315810, 18423767050)
  | 1 => (243540, 30842680, 11142692, 4624018300)
  | 2 => (243540, 30842680, 11142692, 4624018300)
  | _ => (569296, 94307590, 35315810, 18423767050)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_285_96_45.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_219_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_219_71_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 20 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 4 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 3093⟩
  | 1 => ⟨239, 75, 34, 3200000, 225507⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 3093⟩
private def bonds : List AQInterval := [⟨0, 365, 7, 2749387, 3406935, 0, 0, 0⟩, ⟨1, 240, 4, 3406936, 4719599, 0, 0, 0⟩, ⟨2, 245, 3, 4719600, 6093272, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 21 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 4 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 4380⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 225810⟩
  | _ => ⟨384, 129, 62, 4200000, 4380⟩
private def bonds : List AQInterval := [⟨0, 368, 6, 2880458, 3721683, 414333131951, 412202551654, 0⟩, ⟨1, 232, 3, 3721684, 5320819, 16676065325, 16319465415, 0⟩, ⟨2, 267, 4, 5320820, 6093272, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 22 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 4 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 150475⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 236, 4, 3011529, 3655492, 0, 0, 0⟩, ⟨1, 243, 4, 3655493, 4932156, 0, 0, 0⟩, ⟨0, 263, 3, 4932157, 6093272, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 23 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 4 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 99766⟩
  | 1 => ⟨239, 75, 34, 3200000, 225509⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 99766⟩
private def bonds : List AQInterval := [⟨0, 363, 6, 3142600, 3834273, 183921413463, 181924372850, 0⟩, ⟨1, 228, 3, 3834274, 5198810, 22703442135, 22479153015, 0⟩, ⟨2, 264, 3, 5198811, 6093272, 0, 0, 0⟩]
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
  | 0 => (1201761, 252517430, 97164460, 62385694910)
  | 1 => (238260, 29694280, 10894708, 4374234700)
  | 2 => (238260, 29694280, 10894708, 4374234700)
  | _ => (1201761, 252517430, 97164460, 62385694910)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_360_125_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_215_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_215_71_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 24 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 4 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 99786⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 99786⟩
private def bonds : List AQInterval := [⟨0, 365, 6, 3273671, 3794789, 24342516241, 22401362509, 0⟩, ⟨1, 239, 3, 3794790, 5037537, 53154593911, 52907382011, 0⟩, ⟨1, 247, 3, 5037538, 6093272, 0, 0, 0⟩]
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
  | 0 => (1197735, 251068070, 96829875, 61863925310)
  | 1 => (236940, 29410480, 10832712, 4313217700)
  | _ => (1197735, 251068070, 96829875, 61863925310)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_359_125_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_214_71_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 25 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 4 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p25

namespace p26
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 44705⟩
  | 1 => ⟨239, 75, 34, 3200000, 225964⟩
  | _ => ⟨305, 100, 47, 3200000, 44705⟩
private def bonds : List AQInterval := [⟨0, 305, 5, 3404742, 4456189, 0, 0, 0⟩, ⟨1, 165, 1, 4456190, 6093272, 197423847855, 197338953375, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_96_45, Koala7000.Anchor25QCert.UpperLow7040.tailRank_96_45)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_96_45, Koala7000.Anchor25QCert.UpperLow7040.tailRank_96_45)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_96_45.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (554944, 90253150, 34401284, 17278345890)
  | 1 => (235620, 29128000, 10770716, 4252766980)
  | _ => (554944, 90253150, 34401284, 17278345890)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 26) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_279_96_45.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_213_71_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 26 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 26 4 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p26

namespace p27
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 29922⟩
  | 1 => ⟨239, 75, 34, 3200000, 225728⟩
  | _ => ⟨305, 100, 47, 3200000, 29922⟩
private def bonds : List AQInterval := [⟨0, 295, 4, 3535813, 4619297, 180894263909, 180182593372, 0⟩, ⟨1, 204, 2, 4619298, 6093272, 80831658960, 80686237860, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_96_45, Koala7000.Anchor25QCert.UpperLow7040.tailRank_96_45)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_96_45, Koala7000.Anchor25QCert.UpperLow7040.tailRank_96_45)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_96_45.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (552552, 89585782, 34248863, 17092150218)
  | 1 => (234300, 28846840, 10708720, 4192879900)
  | _ => (552552, 89585782, 34248863, 17092150218)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 27) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_278_96_45.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_212_71_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 27 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 27 4 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p27

namespace p28
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 225389⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 225, 3, 3666884, 4475110, 39532242135, 39305865192, 0⟩, ⟨1, 245, 3, 4475111, 6093272, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 28 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 28 4 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p28

namespace p29
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 225394⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 231, 3, 3797955, 4731450, 30783428915, 30552889030, 0⟩, ⟨1, 249, 3, 4731451, 6093272, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 29 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 29 4 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p29

namespace p30
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 225444⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 236, 3, 3929026, 4944851, 43602606975, 43361766528, 0⟩, ⟨1, 250, 3, 4944852, 6093272, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 30 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 30 4 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p30

namespace p31
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 225497⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 240, 3, 4060097, 5110020, 29215402610, 28974614170, 0⟩, ⟨1, 250, 3, 5110021, 6093272, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 31 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 31 4 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 225519⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 244, 3, 4191168, 5236239, 14799398255, 14558669365, 0⟩, ⟨1, 251, 3, 5236240, 6093272, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 32 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 32 4 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p32

namespace p33
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 225545⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 248, 3, 4322239, 5316815, 351393911, 110732908, 0⟩, ⟨1, 251, 3, 5316816, 6093272, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 33 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 33 4 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p33

namespace p34
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 225528⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 251, 3, 4453310, 5325589, 6645780955, 6399195521, 0⟩, ⟨1, 252, 3, 5325590, 6093272, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 34 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 34 4 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p34

namespace p35
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 100402⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 254, 3, 4584381, 5284988, 0, 0, 0⟩, ⟨1, 252, 3, 5284989, 6093272, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 35 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 35 4 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p35

namespace p36
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 224181⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 224181⟩
private def bonds : List AQInterval := [⟨0, 345, 4, 4715452, 5777006, 129210001200, 128007263895, 0⟩, ⟨1, 241, 2, 5777007, 6093272, 66898791610, 66728361098, 0⟩]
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
  | 1, _ => groupStats_203_71_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 36 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 36 4 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p36

namespace p37
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 99996⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 99996⟩
private def bonds : List AQInterval := [⟨0, 339, 4, 4846523, 6093135, 0, 0, 0⟩, ⟨1, 242, 2, 6093136, 6093272, 32082800286, 31920133506, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 37 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 37 4 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p37

namespace p38
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 219, 2, 4977594, 6093272, 91122826620, 90963289788, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 38 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 38 4 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p38

namespace p39
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 223, 2, 5108665, 6093272, 84732420744, 84571343949, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 39 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 39 4 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p39

namespace p40
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 227, 2, 5239736, 6093272, 78242814877, 78080213999, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 40 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 40 4 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p40

namespace p41
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 231, 2, 5370807, 6093272, 89846003193, 89677324245, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 41 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 41 4 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p41

namespace p42
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 232, 2, 5501878, 6093272, 74258806106, 74093217406, 0⟩]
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
  | 0, _ => groupStats_197_71_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 42 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 42 4 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p42

namespace p43
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 238, 2, 5632949, 6093272, 73036394494, 72866347484, 0⟩]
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
  | 0, _ => groupStats_196_71_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 43 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 43 4 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p43

namespace p44
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 239, 2, 5764020, 6093272, 57554797386, 57387819186, 0⟩]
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
  | 0, _ => groupStats_195_71_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 44 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 44 4 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p44

theorem choose (d : Nat) (hd : 4 - 2 ≤ d) (hdHi : d ≤ 44)
    (hLive : lamStartExact d 4 2901 3100 ≤ 6093272) (hReg : Regular d 4 2) : HasBook d 4 2 := by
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
  | 42 => exact p42.offer
  | 43 => exact p43.offer
  | 44 => exact p44.offer
  | _ + 45 => omega

end R4H2

end Koala7000.Anchor25QCert.RegularHigh7040

end BundlePiece1

section BundlePiece2

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularHigh7040

namespace R5H1

namespace p4
private def book : Nat → BankSpec
  | 0 => ⟨377, 112, 54, 4100000, 223348⟩
  | 1 => ⟨239, 75, 34, 3200000, 225380⟩
  | 2 => ⟨239, 75, 34, 3200000, 225211⟩
  | _ => ⟨377, 112, 54, 4100000, 223348⟩
private def bonds : List AQInterval := [⟨0, 311, 10, 518079, 1090565, 89513051100, 85356169305, 0⟩, ⟨1, 207, 6, 1090566, 1775131, 0, 0, 0⟩, ⟨2, 209, 3, 1775132, 6093272, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_107_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_107_53)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_107_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_107_53)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_107_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (951885, 202254525, 66272580, 51357677085)
  | 1 => (259692, 34918561, 11778875, 5597532829)
  | 2 => (259692, 34918561, 11778875, 5597532829)
  | _ => (951885, 202254525, 66272580, 51357677085)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 4) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_373_107_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_235_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_235_70_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 4 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 4 5 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p4

namespace p5
private def book : Nat → BankSpec
  | 0 => ⟨377, 112, 54, 4100000, 29822⟩
  | 1 => ⟨239, 75, 34, 3200000, 150322⟩
  | 2 => ⟨239, 75, 34, 3200000, 44703⟩
  | _ => ⟨377, 112, 54, 4100000, 29822⟩
private def bonds : List AQInterval := [⟨0, 320, 9, 649150, 1276885, 349064595990, 345297403440, 0⟩, ⟨1, 216, 6, 1276886, 2018917, 0, 0, 0⟩, ⟨2, 222, 3, 2018918, 6093272, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_107_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_107_53)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_107_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_107_53)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_107_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (948915, 201146715, 66061215, 50944463955)
  | 1 => (258400, 34614941, 11718882, 5526182129)
  | 2 => (258400, 34614941, 11718882, 5526182129)
  | _ => (948915, 201146715, 66061215, 50944463955)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 5) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_372_107_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_234_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_234_70_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 5 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 5 5 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p5

namespace p6
private def book : Nat → BankSpec
  | 0 => ⟨377, 112, 54, 4100000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 150352⟩
  | 2 => ⟨239, 75, 34, 3200000, 66977⟩
  | _ => ⟨377, 112, 54, 4100000, 1500⟩
private def bonds : List AQInterval := [⟨0, 320, 9, 780221, 1197830, 214948260264, 212331171156, 0⟩, ⟨1, 211, 6, 1197831, 1841273, 0, 0, 0⟩, ⟨2, 195, 2, 1841274, 6093272, 311644397386, 311445896195, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_107_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_107_53)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_107_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_107_53)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_107_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (945945, 200041875, 65849850, 50533463475)
  | 1 => (257108, 34312613, 11658889, 5455437377)
  | 2 => (257108, 34312613, 11658889, 5455437377)
  | _ => (945945, 200041875, 65849850, 50533463475)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 6) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_371_107_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_233_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_233_70_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 6 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 6 5 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p6

namespace p7
private def book : Nat → BankSpec
  | 0 => ⟨377, 112, 54, 4100000, 6292⟩
  | 1 => ⟨239, 75, 34, 3200000, 225594⟩
  | 2 => ⟨239, 75, 34, 3200000, 225268⟩
  | _ => ⟨377, 112, 54, 4100000, 6292⟩
private def bonds : List AQInterval := [⟨0, 313, 9, 911292, 1563368, 56836325364, 54419190864, 0⟩, ⟨1, 203, 5, 1563369, 2488732, 10031092275, 9669480855, 0⟩, ⟨2, 218, 3, 2488733, 6093272, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_107_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_107_53)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_107_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_107_53)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_107_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (942975, 198940005, 65638485, 50124669705)
  | 1 => (255816, 34011577, 11598896, 5385295989)
  | 2 => (255816, 34011577, 11598896, 5385295989)
  | _ => (942975, 198940005, 65638485, 50124669705)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 7) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_370_107_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_232_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_232_70_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 7 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 7 5 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p7

namespace p8
private def book : Nat → BankSpec
  | 0 => ⟨377, 112, 54, 4100000, 1572⟩
  | 1 => ⟨377, 112, 54, 4100000, 9186⟩
  | 2 => ⟨239, 75, 34, 3200000, 225567⟩
  | 3 => ⟨239, 75, 34, 3200000, 225304⟩
  | _ => ⟨377, 112, 54, 4100000, 1572⟩
private def bonds : List AQInterval := [⟨0, 330, 9, 1042363, 1131386, 0, 0, 0⟩, ⟨1, 328, 8, 1131387, 1692527, 259782576759, 257485294971, 0⟩, ⟨2, 208, 5, 1692528, 2661058, 0, 0, 0⟩, ⟨3, 219, 3, 2661059, 6093272, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_112_54, tailRank_112_54)
  | 1 => (baseRank_112_54, tailRank_112_54)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_112_54, tailRank_112_54)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_112_54.symm
  | 1, _ => rank_eq_112_54.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1044890, 225339290, 76041240, 57906843280)
  | 1 => (1044890, 225339290, 76041240, 57906843280)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1044890, 225339290, 76041240, 57906843280)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_377_112_54.symm
  | 1, _ => groupStats_377_112_54.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_107_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_107_53)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_107_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_107_53)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_107_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_107_53)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_107_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_107_53.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (940005, 197841105, 65427120, 49718076705)
  | 1 => (940005, 197841105, 65427120, 49718076705)
  | 2 => (254524, 33711833, 11538903, 5315755381)
  | 3 => (254524, 33711833, 11538903, 5315755381)
  | _ => (940005, 197841105, 65427120, 49718076705)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 8) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_369_107_53.symm
  | 1, _ => groupStats_369_107_53.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_231_70_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_231_70_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2901 3100 6093272 (384, 129, 62, 4200000) 8 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 8 5 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p8

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨377, 112, 54, 4100000, 29839⟩
  | 1 => ⟨239, 75, 34, 3200000, 225397⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨377, 112, 54, 4100000, 29839⟩
private def bonds : List AQInterval := [⟨0, 333, 8, 1173434, 1768991, 276256248501, 273906453141, 0⟩, ⟨1, 219, 5, 1768992, 2567813, 0, 0, 0⟩, ⟨2, 200, 2, 2567814, 6093272, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_107_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_107_53)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_107_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_107_53)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_107_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (937035, 196745175, 65215755, 49313678535)
  | 1 => (253232, 33413381, 11478910, 5246812969)
  | 2 => (253232, 33413381, 11478910, 5246812969)
  | _ => (937035, 196745175, 65215755, 49313678535)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_368_107_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_230_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_230_70_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 9 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 9 5 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨377, 112, 54, 4100000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 225340⟩
  | _ => ⟨377, 112, 54, 4100000, 1500⟩
private def bonds : List AQInterval := [⟨0, 335, 8, 1304505, 1590427, 146220802521, 143944744353, 0⟩, ⟨1, 214, 5, 1590428, 2243981, 15087314023, 14494557193, 0⟩, ⟨1, 185, 2, 2243982, 4452747, 202475096251, 202213622661, 0⟩, ⟨2, 272, 4, 4452748, 6093272, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_107_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_107_53)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_107_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_107_53)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_107_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (934065, 195652215, 65004390, 48911469255)
  | 1 => (251940, 33116221, 11418917, 5178466169)
  | 2 => (251940, 33116221, 11418917, 5178466169)
  | _ => (934065, 195652215, 65004390, 48911469255)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_367_107_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_229_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_229_70_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 10 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 5 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 1020⟩
  | 1 => ⟨384, 129, 62, 4200000, 9207⟩
  | 2 => ⟨239, 75, 34, 3200000, 225511⟩
  | 3 => ⟨239, 75, 34, 3200000, 225352⟩
  | _ => ⟨384, 129, 62, 4200000, 1020⟩
private def bonds : List AQInterval := [⟨0, 355, 9, 1435576, 1462392, 18652337763, 15370465803, 0⟩, ⟨1, 355, 9, 1462393, 2089832, 18652337763, 15370465803, 0⟩, ⟨2, 222, 5, 2089833, 3109445, 0, 0, 0⟩, ⟨3, 224, 3, 3109446, 6093272, 0, 0, 0⟩]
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
  | 0 => (baseRank_124_61, tailRank_124_61)
  | 1 => (baseRank_124_61, tailRank_124_61)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (baseRank_124_61, tailRank_124_61)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => rank_eq_124_61.symm
  | 1, _ => rank_eq_124_61.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1238016, 267956064, 99501816, 68447149856)
  | 1 => (1238016, 267956064, 99501816, 68447149856)
  | 2 => (250648, 32820353, 11358924, 5110712397)
  | 3 => (250648, 32820353, 11358924, 5110712397)
  | _ => (1238016, 267956064, 99501816, 68447149856)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_373_124_61.symm
  | 1, _ => groupStats_373_124_61.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_228_70_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_228_70_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2901 3100 6093272 (384, 129, 62, 4200000) 11 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 5 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨377, 122, 59, 4100000, 9194⟩
  | 1 => ⟨239, 75, 34, 3200000, 2384⟩
  | 2 => ⟨239, 75, 34, 3200000, 225747⟩
  | _ => ⟨377, 122, 59, 4100000, 9194⟩
private def bonds : List AQInterval := [⟨0, 351, 8, 1566647, 2469540, 240701261760, 236811872610, 0⟩, ⟨1, 181, 2, 2469541, 5622196, 169920654613, 169663219808, 0⟩, ⟨2, 277, 4, 5622197, 6093272, 0, 0, 0⟩]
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
  | 0 => (1088550, 229456310, 82637170, 57264694360)
  | 1 => (249356, 32525777, 11298931, 5043549069)
  | 2 => (249356, 32525777, 11298931, 5043549069)
  | _ => (1088550, 229456310, 82637170, 57264694360)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_365_117_58.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_227_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_227_70_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 12 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 5 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 13546⟩
  | 1 => ⟨239, 75, 34, 3200000, 226057⟩
  | _ => ⟨360, 122, 59, 4100000, 13546⟩
private def bonds : List AQInterval := [⟨0, 338, 8, 1697718, 2479823, 29054617434, 26597324796, 0⟩, ⟨1, 163, 2, 2479824, 6093272, 160089308940, 159953897004, 0⟩]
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
  | 0 => (baseRank_117_58, tailRank_117_58)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (baseRank_117_58, tailRank_117_58)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => rank_eq_117_58.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1024830, 206740130, 77677630, 49164661060)
  | 1 => (248064, 32232493, 11238938, 4976973601)
  | _ => (1024830, 206740130, 77677630, 49164661060)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_347_117_58.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_226_70_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 13 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 5 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 4378⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 4378⟩
private def bonds : List AQInterval := [⟨0, 359, 8, 1828789, 2416047, 77747373147, 74870962845, 0⟩, ⟨1, 230, 4, 2416048, 3374266, 31675983229, 31347795239, 0⟩, ⟨1, 207, 2, 3374267, 6093272, 175338922618, 175080815609, 0⟩]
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
  | 0 => (baseRank_124_61, tailRank_124_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (baseRank_124_61, tailRank_124_61)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => rank_eq_124_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1226112, 263527776, 98519829, 66799818784)
  | 1 => (246772, 31940501, 11178945, 4910983409)
  | _ => (1226112, 263527776, 98519829, 66799818784)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_370_124_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_225_70_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 14 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 5 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 20085⟩
  | 1 => ⟨239, 75, 34, 3200000, 2405⟩
  | _ => ⟨384, 129, 62, 4200000, 20085⟩
private def bonds : List AQInterval := [⟨0, 364, 8, 1959860, 2897668, 63493015824, 59126295312, 0⟩, ⟨1, 192, 2, 2897669, 6093272, 191769241320, 191603053944, 0⟩]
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
  | 0 => (baseRank_124_61, tailRank_124_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (baseRank_124_61, tailRank_124_61)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => rank_eq_124_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1222144, 262059616, 98192500, 66256599584)
  | 1 => (245480, 31649801, 11118952, 4845575909)
  | _ => (1222144, 262059616, 98192500, 66256599584)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_369_124_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_224_70_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 15 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 5 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 29884⟩
  | 1 => ⟨239, 75, 34, 3200000, 225354⟩
  | 2 => ⟨239, 75, 34, 3200000, 225233⟩
  | _ => ⟨360, 122, 59, 4100000, 29884⟩
private def bonds : List AQInterval := [⟨0, 342, 7, 2090931, 2737729, 139595503284, 137439489579, 0⟩, ⟨1, 233, 4, 2737730, 3813852, 0, 0, 0⟩, ⟨2, 242, 3, 3813853, 6093272, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 16 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 16 5 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 1500⟩
  | 1 => ⟨360, 122, 59, 4100000, 6293⟩
  | 2 => ⟨239, 75, 34, 3200000, 225531⟩
  | 3 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨384, 129, 62, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 364, 7, 2222002, 2302694, 232388032362, 229838113272, 0⟩, ⟨1, 340, 7, 2302695, 2971315, 0, 0, 0⟩, ⟨2, 229, 4, 2971316, 4297226, 0, 0, 0⟩, ⟨3, 251, 3, 4297227, 6093272, 0, 0, 0⟩]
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
  | 0 => (baseRank_124_61, tailRank_124_61)
  | 1 => (baseRank_117_58, tailRank_117_58)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (baseRank_124_61, tailRank_124_61)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => rank_eq_124_61.symm
  | 1, _ => rank_eq_117_58.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1214208, 259135200, 97537842, 65178950304)
  | 1 => (1010670, 201847850, 76575510, 47474360620)
  | 2 => (242896, 31072277, 10998966, 4716498649)
  | 3 => (242896, 31072277, 10998966, 4716498649)
  | _ => (1214208, 259135200, 97537842, 65178950304)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_367_124_61.symm
  | 1, _ => groupStats_343_117_58.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_222_70_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_222_70_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2901 3100 6093272 (384, 129, 62, 4200000) 17 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 5 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 44558⟩
  | 1 => ⟨239, 75, 34, 3200000, 1715⟩
  | _ => ⟨384, 129, 62, 4200000, 44558⟩
private def bonds : List AQInterval := [⟨0, 367, 7, 2353073, 3271032, 70373150236, 67885341399, 0⟩, ⟨1, 195, 2, 3271033, 5685896, 109272672220, 109022761556, 0⟩, ⟨1, 273, 3, 5685897, 6093272, 0, 0, 0⟩]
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
  | 0 => (baseRank_124_61, tailRank_124_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (baseRank_124_61, tailRank_124_61)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => rank_eq_124_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1210240, 257678944, 97210513, 64644504352)
  | 1 => (241604, 30785453, 10938973, 4652823721)
  | _ => (1210240, 257678944, 97210513, 64644504352)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_366_124_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_221_70_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 18 5 1 bonds = true :=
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
private def bonds : List AQInterval := [⟨0, 220, 4, 2484144, 3974884, 27910295661, 27386913738, 0⟩, ⟨1, 233, 3, 3974885, 6093272, 0, 0, 0⟩]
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
  | 0 => (baseRank_78_37, tailRank_78_37)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (baseRank_78_37, tailRank_78_37)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => rank_eq_78_37.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (264936, 31976525, 13290348, 4502994433)
  | 1 => (240312, 30499921, 10878980, 4589721149)
  | _ => (264936, 31976525, 13290348, 4502994433)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_204_78_37.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_220_70_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 19 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 19 5 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 13569⟩
  | 1 => ⟨239, 75, 34, 3200000, 100427⟩
  | 2 => ⟨239, 75, 34, 3200000, 225362⟩
  | _ => ⟨384, 129, 62, 4200000, 13569⟩
private def bonds : List AQInterval := [⟨0, 371, 7, 2615215, 3239187, 0, 0, 0⟩, ⟨1, 233, 4, 3239188, 4453535, 0, 0, 0⟩, ⟨2, 246, 3, 4453536, 6093272, 0, 0, 0⟩]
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
  | 0 => (baseRank_124_61, tailRank_124_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (baseRank_124_61, tailRank_124_61)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => rank_eq_124_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1202304, 254778336, 96555855, 63584330144)
  | 1 => (239020, 30215681, 10818987, 4527188349)
  | 2 => (239020, 30215681, 10818987, 4527188349)
  | _ => (1202304, 254778336, 96555855, 63584330144)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_364_124_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_219_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_219_70_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 20 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 5 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 20096⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 225421⟩
  | _ => ⟨384, 129, 62, 4200000, 20096⟩
private def bonds : List AQInterval := [⟨0, 362, 6, 2746286, 3429808, 265829531951, 263712988780, 0⟩, ⟨1, 231, 3, 3429809, 4695208, 47858602610, 47615501248, 0⟩, ⟨2, 247, 3, 4695209, 6093272, 0, 0, 0⟩]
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
  | 0 => (baseRank_124_61, tailRank_124_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (baseRank_124_61, tailRank_124_61)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => rank_eq_124_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1198336, 253333984, 96228526, 63058586016)
  | 1 => (237728, 29932733, 10758994, 4465222737)
  | 2 => (237728, 29932733, 10758994, 4465222737)
  | _ => (1198336, 253333984, 96228526, 63058586016)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_363_124_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_218_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_218_70_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 21 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 5 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 66613⟩
  | 1 => ⟨239, 75, 34, 3200000, 225342⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 66613⟩
private def bonds : List AQInterval := [⟨0, 366, 6, 2877357, 3792948, 132219182934, 130135509378, 0⟩, ⟨1, 236, 3, 3792949, 5478672, 12345006975, 12108044424, 0⟩, ⟨2, 267, 3, 5478673, 6093272, 0, 0, 0⟩]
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
  | 0 => (baseRank_124_61, tailRank_124_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (baseRank_124_61, tailRank_124_61)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => rank_eq_124_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1194368, 251893600, 95901197, 62535726624)
  | 1 => (236436, 29651077, 10699001, 4403821729)
  | 2 => (236436, 29651077, 10699001, 4403821729)
  | _ => (1194368, 251893600, 95901197, 62535726624)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_362_124_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_217_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_217_70_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 22 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 5 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 99659⟩
  | 1 => ⟨239, 75, 34, 3200000, 225354⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 99659⟩
private def bonds : List AQInterval := [⟨0, 371, 6, 3008428, 3829672, 172518055714, 170380066603, 0⟩, ⟨1, 236, 3, 3829673, 5453252, 12290606975, 12053651173, 0⟩, ⟨2, 268, 3, 5453253, 6093272, 0, 0, 0⟩]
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
  | 0 => (baseRank_124_61, tailRank_124_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (baseRank_124_61, tailRank_124_61)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => rank_eq_124_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1190400, 250457184, 95573868, 62015744032)
  | 1 => (235144, 29370713, 10639008, 4342982741)
  | 2 => (235144, 29370713, 10639008, 4342982741)
  | _ => (1190400, 250457184, 95573868, 62015744032)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_361_124_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_216_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_216_70_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 23 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 5 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨223, 83, 38, 3200000, 44824⟩
  | 1 => ⟨239, 75, 34, 3200000, 225740⟩
  | 2 => ⟨239, 75, 34, 3200000, 225933⟩
  | _ => ⟨223, 83, 38, 3200000, 44824⟩
private def bonds : List AQInterval := [⟨0, 207, 3, 3139499, 3959584, 55848989823, 55599820713, 0⟩, ⟨1, 196, 2, 3959585, 5665468, 93388464840, 93243820272, 0⟩, ⟨2, 205, 2, 5665469, 6093272, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_83_38, Koala7000.Anchor25QCert.HighRoute7040.tailRank_83_38)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_83_38, Koala7000.Anchor25QCert.HighRoute7040.tailRank_83_38)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_83_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (327405, 43027595, 17461470, 6612745295)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (327405, 43027595, 17461470, 6612745295)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_223_83_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_78_37, tailRank_78_37)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (baseRank_78_37, tailRank_78_37)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => rank_eq_78_37.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (256956, 30364565, 12877193, 4177362553)
  | 1 => (233852, 29091641, 10579015, 4282703189)
  | 2 => (233852, 29091641, 10579015, 4282703189)
  | _ => (256956, 30364565, 12877193, 4177362553)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_199_78_37.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_215_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_215_70_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 24 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 5 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨223, 83, 38, 3200000, 100458⟩
  | 1 => ⟨239, 75, 34, 3200000, 225728⟩
  | 2 => ⟨239, 75, 34, 3200000, 226008⟩
  | _ => ⟨223, 83, 38, 3200000, 100458⟩
private def bonds : List AQInterval := [⟨0, 211, 3, 3270570, 4173466, 38370584577, 38121501219, 0⟩, ⟨1, 199, 2, 4173467, 6009907, 83980461900, 83835817332, 0⟩, ⟨2, 205, 2, 6009908, 6093272, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_83_38, Koala7000.Anchor25QCert.HighRoute7040.tailRank_83_38)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_83_38, Koala7000.Anchor25QCert.HighRoute7040.tailRank_83_38)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_83_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (327405, 43027595, 17461470, 6612745295)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (327405, 43027595, 17461470, 6612745295)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_223_83_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_78_37, tailRank_78_37)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (baseRank_78_37, tailRank_78_37)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => rank_eq_78_37.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (255360, 30046961, 12794562, 4114159357)
  | 1 => (232560, 28813861, 10519022, 4222980489)
  | 2 => (232560, 28813861, 10519022, 4222980489)
  | _ => (255360, 30046961, 12794562, 4114159357)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_198_78_37.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_214_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_214_70_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 25 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 5 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p25

namespace p26
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 29922⟩
  | 1 => ⟨239, 75, 34, 3200000, 225719⟩
  | _ => ⟨305, 100, 47, 3200000, 29922⟩
private def bonds : List AQInterval := [⟨0, 292, 4, 3401641, 4312378, 141335853672, 140625026760, 0⟩, ⟨1, 201, 2, 4312379, 6093272, 71577261900, 71434156104, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_95_46, Koala7000.Anchor25QCert.UpperLow7040.tailRank_95_46)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_95_46, Koala7000.Anchor25QCert.UpperLow7040.tailRank_95_46)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_95_46.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (546375, 88734825, 33576330, 16979080175)
  | 1 => (231268, 28537373, 10459029, 4163812057)
  | _ => (546375, 88734825, 33576330, 16979080175)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 26) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_279_95_46.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_213_70_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 26 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 26 5 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p26

namespace p27
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 66660⟩
  | 1 => ⟨239, 75, 34, 3200000, 225360⟩
  | _ => ⟨384, 129, 62, 4200000, 66660⟩
private def bonds : List AQInterval := [⟨0, 360, 5, 3532712, 4388157, 289640348340, 287925061009, 0⟩, ⟨1, 245, 3, 4388158, 6093272, 0, 0, 0⟩]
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
  | 0 => (baseRank_124_61, tailRank_124_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (baseRank_124_61, tailRank_124_61)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => rank_eq_124_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1174528, 244751200, 94264552, 59964422944)
  | 1 => (229976, 28262177, 10399036, 4105195309)
  | _ => (1174528, 244751200, 94264552, 59964422944)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 27) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_357_124_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_212_70_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 27 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 27 5 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p27

namespace p28
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 231, 3, 3663783, 4614193, 23279415731, 23044572763, 0⟩, ⟨0, 211, 2, 4614194, 6093272, 71672400537, 71427154656, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 28 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 28 5 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p28

namespace p29
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 150337⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 235, 3, 3794854, 4773094, 9042611349, 8807794980, 0⟩, ⟨1, 252, 3, 4773095, 6093272, 0, 0, 0⟩]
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
  | 0 => (227392, 27715661, 10279050, 3989606529)
  | 1 => (227392, 27715661, 10279050, 3989606529)
  | _ => (227392, 27715661, 10279050, 3989606529)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 29) (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_210_70_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_210_70_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 29 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 29 5 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p29

namespace p30
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 66990⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 239, 3, 3925925, 4833733, 17564193911, 17321397445, 0⟩, ⟨1, 253, 3, 4833734, 6093272, 0, 0, 0⟩]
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
  | 0 => (226100, 27444341, 10219057, 3932629329)
  | 1 => (226100, 27444341, 10219057, 3932629329)
  | _ => (226100, 27444341, 10219057, 3932629329)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 30) (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_209_70_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_209_70_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 30 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 30 5 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p30

namespace p31
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 20068⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 245, 3, 4056996, 4688369, 7324180955, 7077511357, 0⟩, ⟨1, 251, 3, 4688370, 6093272, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 31 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 31 5 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 20073⟩
  | 1 => ⟨239, 75, 34, 3200000, 225784⟩
  | _ => ⟨239, 75, 34, 3200000, 20073⟩
private def bonds : List AQInterval := [⟨0, 240, 3, 4188067, 5240818, 0, 0, 0⟩, ⟨1, 208, 2, 5240819, 6093272, 575670720, 444875100, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 32 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 32 5 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p32

namespace p33
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 2997⟩
  | 1 => ⟨239, 75, 34, 3200000, 225866⟩
  | _ => ⟨305, 100, 47, 3200000, 2997⟩
private def bonds : List AQInterval := [⟨0, 278, 3, 4319138, 5618643, 143675594720, 143179273657, 0⟩, ⟨1, 208, 2, 5618644, 6093272, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_95_46, Koala7000.Anchor25QCert.UpperLow7040.tailRank_95_46)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_95_46, Koala7000.Anchor25QCert.UpperLow7040.tailRank_95_46)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_95_46.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (529925, 84194625, 32537677, 15725919175)
  | 1 => (222224, 26638133, 10039078, 3764935481)
  | _ => (529925, 84194625, 32537677, 15725919175)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 33) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_272_95_46.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_206_70_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 33 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 33 5 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p33

namespace p34
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 44718⟩
  | 1 => ⟨239, 75, 34, 3200000, 225909⟩
  | _ => ⟨305, 100, 47, 3200000, 44718⟩
private def bonds : List AQInterval := [⟨0, 281, 3, 4450209, 5908542, 158923571402, 158416101388, 0⟩, ⟨1, 209, 2, 5908543, 6093272, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_95_46, Koala7000.Anchor25QCert.UpperLow7040.tailRank_95_46)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_95_46, Koala7000.Anchor25QCert.UpperLow7040.tailRank_95_46)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_95_46.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (527575, 83555425, 32389298, 15552056775)
  | 1 => (220932, 26371981, 9979085, 3710108169)
  | _ => (527575, 83555425, 32389298, 15552056775)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 34) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_271_95_46.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_205_70_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 34 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 34 5 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p34

namespace p35
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 99834⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 99834⟩
private def bonds : List AQInterval := [⟨0, 352, 4, 4581280, 5597828, 195813412704, 194529546861, 0⟩, ⟨1, 236, 2, 5597829, 6093272, 47673200286, 47508599322, 0⟩]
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
  | 0 => (baseRank_124_61, tailRank_124_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (baseRank_124_61, tailRank_124_61)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => rank_eq_124_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1142784, 233529696, 91645920, 55997454624)
  | 1 => (219640, 26107121, 9919092, 3655811869)
  | _ => (1142784, 233529696, 91645920, 55997454624)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 35) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_349_124_61.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_204_70_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 35 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 35 5 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p35

namespace p36
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 99876⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 99876⟩
private def bonds : List AQInterval := [⟨0, 350, 4, 4712351, 5936788, 44348915520, 43120184640, 0⟩, ⟨1, 245, 2, 5936789, 6093272, 37970785870, 37801665458, 0⟩]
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
  | 0 => (baseRank_124_61, tailRank_124_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (baseRank_124_61, tailRank_124_61)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => rank_eq_124_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1138816, 232144864, 91318591, 55514148256)
  | 1 => (218348, 25843553, 9859099, 3602043997)
  | _ => (1138816, 232144864, 91318591, 55514148256)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 36) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_348_124_61.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_203_70_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 36 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 36 5 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p36

namespace p37
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 149545⟩
  | _ => ⟨384, 129, 62, 4200000, 149545⟩
private def bonds : List AQInterval := [⟨0, 354, 4, 4843422, 6093272, 0, 0, 0⟩]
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
  | 0 => (baseRank_124_61, tailRank_124_61)
  | _ => (baseRank_124_61, tailRank_124_61)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => rank_eq_124_61.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1134848, 230764000, 90991262, 55033607584)
  | _ => (1134848, 230764000, 90991262, 55033607584)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 37) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_347_124_61.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 37 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 37 5 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p37

namespace p38
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 224022⟩
  | _ => ⟨384, 129, 62, 4200000, 224022⟩
private def bonds : List AQInterval := [⟨0, 359, 4, 4974493, 6093272, 17800629840, 16540393437, 0⟩]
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
  | 0 => (baseRank_124_61, tailRank_124_61)
  | _ => (baseRank_124_61, tailRank_124_61)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => rank_eq_124_61.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1130880, 229387104, 90663933, 54555824672)
  | _ => (1130880, 229387104, 90663933, 54555824672)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 38) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_346_124_61.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 38 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 38 5 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p38

namespace p39
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 227, 2, 5105564, 6093272, 74857209025, 74692704929, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 39 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 39 5 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p39

namespace p40
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 228, 2, 5236635, 6093272, 59657211949, 59495754431, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 40 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 40 5 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p40

namespace p41
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 232, 2, 5367706, 6093272, 70252400286, 70084998090, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 41 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 41 5 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p41

namespace p42
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 236, 2, 5498777, 6093272, 63084394494, 62915582154, 0⟩]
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
  | 0 => (210596, 24289277, 9499141, 3290389049)
  | _ => (210596, 24289277, 9499141, 3290389049)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 42) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_197_70_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 42 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 42 5 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p42

namespace p43
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 237, 2, 5629848, 6093272, 48079597386, 47913794703, 0⟩]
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
  | 0 => (209304, 24034753, 9439148, 3240247821)
  | _ => (209304, 24034753, 9439148, 3240247821)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 43) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_196_70_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 43 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 43 5 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p43

namespace p44
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 239, 2, 5760919, 6093272, 35676397386, 35512133475, 0⟩]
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
  | 0 => (208012, 23781521, 9379155, 3190614349)
  | _ => (208012, 23781521, 9379155, 3190614349)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 44) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_195_70_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 44 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 44 5 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p44

theorem choose (d : Nat) (hd : 5 - 1 ≤ d) (hdHi : d ≤ 44)
    (hLive : lamStartExact d 5 2901 3100 ≤ 6093272) (hReg : Regular d 5 1) : HasBook d 5 1 := by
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

end R5H1

end Koala7000.Anchor25QCert.RegularHigh7040

end BundlePiece2

section BundlePiece3

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularHigh7040

namespace R5H2

namespace p3
private def book : Nat → BankSpec
  | 0 => ⟨191, 55, 25, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 225422⟩
  | 2 => ⟨239, 75, 34, 3200000, 225180⟩
  | _ => ⟨191, 55, 25, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 154, 5, 387008, 946779, 0, 0, 0⟩, ⟨1, 200, 6, 946780, 1620206, 0, 0, 0⟩, ⟨2, 208, 3, 1620207, 6093272, 0, 0, 0⟩]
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
  | 0 => (baseRank_50_23, tailRank_50_23)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (baseRank_50_23, tailRank_50_23)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => rank_eq_50_23.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (110208, 11699128, 3569344, 1495147192)
  | 1 => (259974, 35086623, 11770198, 5647514301)
  | 2 => (259974, 35086623, 11770198, 5647514301)
  | _ => (110208, 11699128, 3569344, 1495147192)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 3) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_188_50_23.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_236_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_236_70_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 3 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 3 5 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p3

namespace p4
private def book : Nat → BankSpec
  | 0 => ⟨377, 112, 54, 4100000, 223252⟩
  | 1 => ⟨239, 75, 34, 3200000, 225352⟩
  | 2 => ⟨239, 75, 34, 3200000, 225023⟩
  | _ => ⟨377, 112, 54, 4100000, 223252⟩
private def bonds : List AQInterval := [⟨0, 316, 10, 518079, 1165676, 60603951100, 56449868552, 0⟩, ⟨1, 211, 6, 1165677, 1909640, 0, 0, 0⟩, ⟨2, 221, 3, 1909641, 6093272, 0, 0, 0⟩]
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
  | 0 => (baseRank_107_52, tailRank_107_52)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (baseRank_107_52, tailRank_107_52)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => rank_eq_107_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (951244, 202117832, 66204314, 51323040356)
  | 1 => (258687, 34782891, 11710545, 5575833549)
  | 2 => (258687, 34782891, 11710545, 5575833549)
  | _ => (951244, 202117832, 66204314, 51323040356)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 4) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_373_107_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_235_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_235_70_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 4 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 4 5 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p4

namespace p5
private def book : Nat → BankSpec
  | 0 => ⟨377, 112, 54, 4100000, 20040⟩
  | 1 => ⟨239, 75, 34, 3200000, 2914⟩
  | 2 => ⟨239, 75, 34, 3200000, 225035⟩
  | _ => ⟨377, 112, 54, 4100000, 20040⟩
private def bonds : List AQInterval := [⟨0, 322, 9, 649150, 1293389, 322865595990, 319100940270, 0⟩, ⟨1, 217, 6, 1293390, 2065280, 0, 0, 0⟩, ⟨2, 223, 3, 2065281, 6093272, 0, 0, 0⟩]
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
  | 0 => (baseRank_107_52, tailRank_107_52)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (baseRank_107_52, tailRank_107_52)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => rank_eq_107_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (948276, 201010768, 65993162, 50910105484)
  | 1 => (257400, 34480446, 11650892, 5504758974)
  | 2 => (257400, 34480446, 11650892, 5504758974)
  | _ => (948276, 201010768, 65993162, 50910105484)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 5) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_372_107_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_234_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_234_70_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 5 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 5 5 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p5

namespace p6
private def book : Nat → BankSpec
  | 0 => ⟨377, 112, 54, 4100000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 150451⟩
  | 3 => ⟨239, 75, 34, 3200000, 225076⟩
  | _ => ⟨377, 112, 54, 4100000, 1500⟩
private def bonds : List AQInterval := [⟨0, 322, 9, 780221, 953049, 201177595990, 197424723230, 0⟩, ⟨1, 207, 6, 953050, 1486041, 0, 0, 0⟩, ⟨2, 213, 6, 1486042, 2312322, 0, 0, 0⟩, ⟨3, 225, 3, 2312323, 6093272, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_112_54, tailRank_112_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_112_54, tailRank_112_54)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_112_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1044890, 225339290, 76041240, 57906843280)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1044890, 225339290, 76041240, 57906843280)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_377_112_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_107_52, tailRank_107_52)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (baseRank_107_52, tailRank_107_52)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => rank_eq_107_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (945308, 199906672, 65782010, 50499381772)
  | 1 => (256113, 34179288, 11591239, 5434288002)
  | 2 => (256113, 34179288, 11591239, 5434288002)
  | 3 => (256113, 34179288, 11591239, 5434288002)
  | _ => (945308, 199906672, 65782010, 50499381772)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 6) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_371_107_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_233_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_233_70_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_233_70_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2901 3100 6093272 (384, 129, 62, 4200000) 6 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 6 5 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p6

namespace p7
private def book : Nat → BankSpec
  | 0 => ⟨377, 112, 54, 4100000, 13548⟩
  | 1 => ⟨239, 75, 34, 3200000, 225594⟩
  | 2 => ⟨239, 75, 34, 3200000, 225268⟩
  | _ => ⟨377, 112, 54, 4100000, 13548⟩
private def bonds : List AQInterval := [⟨0, 313, 9, 911292, 1563368, 40026325364, 37610818564, 0⟩, ⟨1, 203, 5, 1563369, 2488732, 0, 0, 0⟩, ⟨2, 218, 3, 2488733, 6093272, 0, 0, 0⟩]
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
  | 0 => (baseRank_107_52, tailRank_107_52)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (baseRank_107_52, tailRank_107_52)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => rank_eq_107_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (942340, 198805544, 65570858, 50090863284)
  | 1 => (254826, 33879417, 11531586, 5364418059)
  | 2 => (254826, 33879417, 11531586, 5364418059)
  | _ => (942340, 198805544, 65570858, 50090863284)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 7) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_370_107_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_232_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_232_70_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 7 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 7 5 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p7

namespace p8
private def book : Nat → BankSpec
  | 0 => ⟨346, 104, 50, 4100000, 99731⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨346, 104, 50, 4100000, 99731⟩
private def bonds : List AQInterval := [⟨0, 302, 8, 1042363, 1646872, 77950780200, 75315171042, 0⟩, ⟨1, 219, 5, 1646873, 2445461, 0, 0, 0⟩, ⟨1, 198, 2, 2445462, 6093272, 0, 0, 0⟩]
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
  | 0 => (baseRank_99_48, tailRank_99_48)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (baseRank_99_48, tailRank_99_48)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => rank_eq_99_48.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (737646, 142377144, 47459244, 32789242486)
  | 1 => (253539, 33580833, 11471933, 5295146571)
  | _ => (737646, 142377144, 47459244, 32789242486)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 8) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_338_99_48.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_231_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 8 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 8 5 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p8

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨377, 112, 54, 4100000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 225396⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨377, 112, 54, 4100000, 1500⟩
private def bonds : List AQInterval := [⟨0, 334, 8, 1173434, 1767643, 177507163007, 174171403669, 0⟩, ⟨1, 219, 5, 1767644, 2585184, 0, 0, 0⟩, ⟨2, 200, 2, 2585185, 6093272, 0, 0, 0⟩]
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
  | 0 => (baseRank_107_52, tailRank_107_52)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (baseRank_107_52, tailRank_107_52)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => rank_eq_107_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (936404, 196612192, 65148554, 49280418236)
  | 1 => (252252, 33283536, 11412280, 5226470964)
  | 2 => (252252, 33283536, 11412280, 5226470964)
  | _ => (936404, 196612192, 65148554, 49280418236)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_368_107_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_230_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_230_70_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 9 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 9 5 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨377, 112, 54, 4100000, 29864⟩
  | 1 => ⟨239, 75, 34, 3200000, 2329⟩
  | _ => ⟨377, 112, 54, 4100000, 29864⟩
private def bonds : List AQInterval := [⟨0, 329, 8, 1304505, 2352770, 110932257645, 108721200684, 0⟩, ⟨1, 180, 1, 2352771, 6093272, 366902209638, 366781117095, 0⟩]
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
  | 0 => (baseRank_107_52, tailRank_107_52)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (baseRank_107_52, tailRank_107_52)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => rank_eq_107_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (933436, 195519968, 64937402, 48878479804)
  | 1 => (250965, 32987526, 11352627, 5158388664)
  | _ => (933436, 195519968, 64937402, 48878479804)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_367_107_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_229_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 10 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 5 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 20066⟩
  | 1 => ⟨239, 75, 34, 3200000, 2384⟩
  | _ => ⟨384, 129, 62, 4200000, 20066⟩
private def bonds : List AQInterval := [⟨0, 360, 9, 1435576, 2444823, 17219950713, 13863955280, 0⟩, ⟨1, 165, 1, 2444824, 6093272, 313900631685, 313794867312, 0⟩]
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
  | 0 => (baseRank_124_60, tailRank_124_60)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (baseRank_124_60, tailRank_124_60)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => rank_eq_124_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1237080, 267752485, 99386690, 68395278575)
  | 1 => (249678, 32692803, 11292974, 5090897097)
  | _ => (1237080, 267752485, 99386690, 68395278575)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_373_124_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_228_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 11 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 5 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨377, 122, 59, 4100000, 6298⟩
  | 1 => ⟨239, 75, 34, 3200000, 2395⟩
  | 2 => ⟨239, 75, 34, 3200000, 225465⟩
  | _ => ⟨377, 122, 59, 4100000, 6298⟩
private def bonds : List AQInterval := [⟨0, 344, 8, 1566647, 2409723, 209585385030, 206938947300, 0⟩, ⟨1, 205, 3, 2409724, 4517929, 119897037726, 119658940152, 0⟩, ⟨2, 267, 4, 4517930, 6093272, 0, 0, 0⟩]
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
  | 0 => (1087935, 229326084, 82565523, 57232273024)
  | 1 => (248391, 32399367, 11233321, 5023993689)
  | 2 => (248391, 32399367, 11233321, 5023993689)
  | _ => (1087935, 229326084, 82565523, 57232273024)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_365_117_57.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_227_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_227_70_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 12 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 5 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 20069⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨360, 122, 59, 4100000, 20069⟩
private def bonds : List AQInterval := [⟨0, 344, 8, 1697718, 2278223, 9252684000, 5593035177, 0⟩, ⟨1, 226, 4, 2278224, 3226216, 42027983229, 41698510944, 0⟩, ⟨1, 206, 2, 3226217, 6093272, 0, 0, 0⟩]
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
  | 0 => (1024251, 206622738, 77610177, 49136816014)
  | 1 => (247104, 32107218, 11173668, 4957675866)
  | _ => (1024251, 206622738, 77610177, 49136816014)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_347_117_57.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_226_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 13 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 5 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 9210⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 9210⟩
private def bonds : List AQInterval := [⟨0, 359, 8, 1828789, 2438969, 54727173147, 51852938802, 0⟩, ⟨1, 223, 4, 2438970, 3399387, 0, 0, 0⟩, ⟨1, 207, 2, 3399388, 6093272, 164607220625, 164350445018, 0⟩]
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
  | 0 => (baseRank_124_60, tailRank_124_60)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (baseRank_124_60, tailRank_124_60)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => rank_eq_124_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1225185, 263327545, 98405810, 66749192965)
  | 1 => (245817, 31816356, 11114015, 4891941054)
  | _ => (1225185, 263327545, 98405810, 66749192965)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_370_124_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_225_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 14 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 5 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 20085⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 225421⟩
  | _ => ⟨384, 129, 62, 4200000, 20085⟩
private def bonds : List AQInterval := [⟨0, 364, 8, 1959860, 2595793, 28565815824, 24202396764, 0⟩, ⟨1, 232, 4, 2595794, 3620654, 0, 0, 0⟩, ⟨2, 229, 3, 3620655, 6093272, 0, 0, 0⟩]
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
  | 0 => (baseRank_124_60, tailRank_124_60)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (baseRank_124_60, tailRank_124_60)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => rank_eq_124_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1221220, 261860495, 98078850, 66206384465)
  | 1 => (244530, 31526781, 11054362, 4826786679)
  | 2 => (244530, 31526781, 11054362, 4826786679)
  | _ => (1221220, 261860495, 98078850, 66206384465)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_369_124_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_224_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_224_70_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 15 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 5 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 44582⟩
  | 1 => ⟨239, 75, 34, 3200000, 225357⟩
  | 2 => ⟨239, 75, 34, 3200000, 66949⟩
  | _ => ⟨360, 122, 59, 4100000, 44582⟩
private def bonds : List AQInterval := [⟨0, 343, 7, 2090931, 2700219, 132522977166, 130357279440, 0⟩, ⟨1, 232, 4, 2700220, 3747983, 0, 0, 0⟩, ⟨2, 242, 3, 3747984, 6093272, 45023368134, 44766931542, 0⟩]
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
  | 0 => (1013637, 202950294, 76784286, 47866143314)
  | 1 => (243243, 31238493, 10994709, 4762210167)
  | 2 => (243243, 31238493, 10994709, 4762210167)
  | _ => (1013637, 202950294, 76784286, 47866143314)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_344_117_57.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_223_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_223_70_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 16 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 16 5 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 6291⟩
  | 1 => ⟨239, 75, 34, 3200000, 1715⟩
  | _ => ⟨360, 122, 59, 4100000, 6291⟩
private def bonds : List AQInterval := [⟨0, 342, 7, 2222002, 3064165, 0, 0, 0⟩, ⟨1, 189, 2, 3064166, 4930478, 136496127739, 136242839664, 0⟩, ⟨1, 242, 3, 4930479, 6093272, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 17 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 5 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 66582⟩
  | 1 => ⟨239, 75, 34, 3200000, 1715⟩
  | _ => ⟨384, 129, 62, 4200000, 66582⟩
private def bonds : List AQInterval := [⟨0, 367, 7, 2353073, 3258087, 50465150236, 47979223179, 0⟩, ⟨1, 195, 2, 3258088, 5613979, 112997864204, 112747491383, 0⟩, ⟨1, 272, 3, 5613980, 6093272, 0, 0, 0⟩]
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
  | 0 => (baseRank_124_60, tailRank_124_60)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (baseRank_124_60, tailRank_124_60)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => rank_eq_124_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1209325, 257483135, 97097970, 64595508055)
  | 1 => (240669, 30665778, 10875403, 4634780436)
  | _ => (1209325, 257483135, 97097970, 64595508055)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_366_124_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_221_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 18 5 2 bonds = true :=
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
private def bonds : List AQInterval := [⟨0, 222, 4, 2484144, 4002339, 21392265730, 20869692450, 0⟩, ⟨1, 234, 3, 4002340, 6093272, 0, 0, 0⟩]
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
  | 0, _ => groupStats_204_78_36.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_220_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 19 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 19 5 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 9216⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 225377⟩
  | _ => ⟨384, 129, 62, 4200000, 9216⟩
private def bonds : List AQInterval := [⟨0, 372, 7, 2615215, 3260109, 0, 0, 0⟩, ⟨1, 227, 3, 3260110, 4498942, 54319406975, 54077236975, 0⟩, ⟨2, 246, 3, 4498943, 6093272, 0, 0, 0⟩]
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
  | 0 => (baseRank_124_60, tailRank_124_60)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (baseRank_124_60, tailRank_124_60)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => rank_eq_124_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1201395, 254584720, 96444050, 63536135390)
  | 1 => (238095, 30098211, 10756097, 4509631269)
  | 2 => (238095, 30098211, 10756097, 4509631269)
  | _ => (1201395, 254584720, 96444050, 63536135390)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_364_124_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_219_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_219_70_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 20 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 5 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 20098⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 225561⟩
  | _ => ⟨384, 129, 62, 4200000, 20098⟩
private def bonds : List AQInterval := [⟨0, 361, 6, 2746286, 3638403, 240520357428, 238416320948, 0⟩, ⟨1, 232, 3, 3638404, 5247855, 0, 0, 0⟩, ⟨2, 249, 3, 5247856, 6093272, 0, 0, 0⟩]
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
  | 0 => (baseRank_124_60, tailRank_124_60)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (baseRank_124_60, tailRank_124_60)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => rank_eq_124_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1197430, 253141460, 96117090, 63010788750)
  | 1 => (236808, 29816358, 10696444, 4447905462)
  | 2 => (236808, 29816358, 10696444, 4447905462)
  | _ => (1197430, 253141460, 96117090, 63010788750)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_363_124_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_218_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_218_70_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 21 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 5 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 66607⟩
  | 1 => ⟨239, 75, 34, 3200000, 225338⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 66607⟩
private def bonds : List AQInterval := [⟨0, 367, 6, 2877357, 3781968, 123949357428, 121856339683, 0⟩, ⟨1, 236, 3, 3781969, 5460345, 4953006975, 4716961494, 0⟩, ⟨2, 268, 3, 5460346, 6093272, 0, 0, 0⟩]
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
  | 0 => (baseRank_124_60, tailRank_124_60)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (baseRank_124_60, tailRank_124_60)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => rank_eq_124_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1193465, 251702165, 95790130, 62488324665)
  | 1 => (235521, 29535792, 10636791, 4386742074)
  | 2 => (235521, 29535792, 10636791, 4386742074)
  | _ => (1193465, 251702165, 95790130, 62488324665)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_362_124_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_217_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_217_70_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 22 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 5 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 6232⟩
  | 1 => ⟨239, 75, 34, 3200000, 225761⟩
  | 2 => ⟨239, 75, 34, 3200000, 225879⟩
  | _ => ⟨305, 100, 47, 3200000, 6232⟩
private def bonds : List AQInterval := [⟨0, 305, 5, 3008428, 3790086, 0, 0, 0⟩, ⟨1, 193, 2, 3790087, 5413255, 98284467780, 98140382982, 0⟩, ⟨2, 205, 2, 5413256, 6093272, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_95_45, Koala7000.Anchor25QCert.UpperLow7040.tailRank_95_45)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_95_45, Koala7000.Anchor25QCert.UpperLow7040.tailRank_95_45)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_95_45.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (552483, 90560683, 33933395, 17505838315)
  | 1 => (234234, 29256513, 10577138, 4326138531)
  | 2 => (234234, 29256513, 10577138, 4326138531)
  | _ => (552483, 90560683, 33933395, 17505838315)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_282_95_45.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_216_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_216_70_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 23 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 5 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨223, 83, 38, 3200000, 67072⟩
  | 1 => ⟨239, 75, 34, 3200000, 225734⟩
  | 2 => ⟨239, 75, 34, 3200000, 225965⟩
  | _ => ⟨223, 83, 38, 3200000, 67072⟩
private def bonds : List AQInterval := [⟨0, 209, 3, 3139499, 4020502, 55292179348, 55038920741, 0⟩, ⟨1, 197, 2, 4020503, 5810454, 91823661900, 91678044285, 0⟩, ⟨2, 205, 2, 5810455, 6093272, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_83_38, Koala7000.Anchor25QCert.HighRoute7040.tailRank_83_38)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_83_38, Koala7000.Anchor25QCert.HighRoute7040.tailRank_83_38)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_83_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (327405, 43027595, 17461470, 6612745295)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (327405, 43027595, 17461470, 6612745295)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_223_83_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.TailLow7040.baseRank_78_36, Koala7000.Anchor25QCert.TailLow7040.tailRank_78_36)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (Koala7000.Anchor25QCert.TailLow7040.baseRank_78_36, Koala7000.Anchor25QCert.TailLow7040.tailRank_78_36)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.TailLow7040.rank_eq_78_36.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (256151, 30268775, 12816023, 4164224533)
  | 1 => (232947, 28978521, 10517485, 4266092259)
  | 2 => (232947, 28978521, 10517485, 4266092259)
  | _ => (256151, 30268775, 12816023, 4164224533)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_199_78_36.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_215_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_215_70_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 24 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 5 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 6234⟩
  | 1 => ⟨239, 75, 34, 3200000, 225727⟩
  | 2 => ⟨239, 75, 34, 3200000, 225988⟩
  | _ => ⟨305, 100, 47, 3200000, 6234⟩
private def bonds : List AQInterval := [⟨0, 290, 4, 3270570, 4167416, 124014274164, 123313731537, 0⟩, ⟨1, 199, 2, 4167417, 6006726, 79468461900, 79324377102, 0⟩, ⟨2, 206, 2, 6006727, 6093272, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_95_45, Koala7000.Anchor25QCert.UpperLow7040.tailRank_95_45)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_95_45, Koala7000.Anchor25QCert.UpperLow7040.tailRank_95_45)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_95_45.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (547791, 89239885, 33637385, 17134032505)
  | 1 => (231660, 28701816, 10457832, 4206600684)
  | 2 => (231660, 28701816, 10457832, 4206600684)
  | _ => (547791, 89239885, 33637385, 17134032505)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_280_95_45.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_214_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_214_70_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 25 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 5 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p25

namespace p26
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 44678⟩
  | 1 => ⟨239, 75, 34, 3200000, 225720⟩
  | 2 => ⟨239, 75, 34, 3200000, 225996⟩
  | _ => ⟨305, 100, 47, 3200000, 44678⟩
private def bonds : List AQInterval := [⟨0, 293, 4, 3401641, 4227210, 135595043454, 134880872214, 0⟩, ⟨1, 200, 2, 4227211, 6045790, 82415658960, 82270041345, 0⟩, ⟨2, 206, 2, 6045791, 6093272, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_95_45, Koala7000.Anchor25QCert.UpperLow7040.tailRank_95_45)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_95_45, Koala7000.Anchor25QCert.UpperLow7040.tailRank_95_45)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_95_45.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (545445, 88583005, 33489380, 16950106105)
  | 1 => (230373, 28426398, 10398179, 4147661232)
  | 2 => (230373, 28426398, 10398179, 4147661232)
  | _ => (545445, 88583005, 33489380, 16950106105)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 26) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_279_95_45.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_213_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_213_70_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3100 6093272 (384, 129, 62, 4200000) 26 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 26 5 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p26

namespace p27
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 66654⟩
  | 1 => ⟨239, 75, 34, 3200000, 225340⟩
  | _ => ⟨384, 129, 62, 4200000, 66654⟩
private def bonds : List AQInterval := [⟨0, 361, 5, 3532712, 4442600, 285578926996, 283855549996, 0⟩, ⟨1, 247, 3, 4442601, 6093272, 0, 0, 0⟩]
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
  | 0 => (baseRank_124_60, tailRank_124_60)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (baseRank_124_60, tailRank_124_60)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => rank_eq_124_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1173640, 244565165, 94155330, 59918965015)
  | 1 => (229086, 28152267, 10338526, 4089271329)
  | _ => (1173640, 244565165, 94155330, 59918965015)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 27) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_357_124_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_212_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 27 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 27 5 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p27

namespace p28
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 231, 3, 3663783, 4620341, 15951415731, 15717481893, 0⟩, ⟨0, 212, 2, 4620342, 6093272, 79679595596, 79433356323, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 28 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 28 5 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p28

namespace p29
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 66989⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 236, 3, 3794854, 4763700, 3932206975, 3696288137, 0⟩, ⟨1, 252, 3, 4763701, 6093272, 0, 0, 0⟩]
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
  | 0 => (226512, 27607866, 10219220, 3974129874)
  | 1 => (226512, 27607866, 10219220, 3974129874)
  | _ => (226512, 27607866, 10219220, 3974129874)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 29) (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_210_70_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_210_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 29 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 29 5 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p29

namespace p30
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 225557⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 239, 3, 3925925, 4759237, 9980193911, 9738338335, 0⟩, ⟨1, 241, 3, 4759238, 6093272, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 30 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 30 5 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p30

namespace p31
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 29939⟩
  | 1 => ⟨239, 75, 34, 3200000, 150561⟩
  | _ => ⟨239, 75, 34, 3200000, 29939⟩
private def bonds : List AQInterval := [⟨0, 243, 3, 4056996, 5274072, 0, 0, 0⟩, ⟨1, 243, 3, 5274073, 6093272, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 31 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 31 5 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 20096⟩
  | 1 => ⟨239, 75, 34, 3200000, 225797⟩
  | _ => ⟨305, 100, 47, 3200000, 20096⟩
private def bonds : List AQInterval := [⟨0, 302, 4, 4188067, 5387516, 0, 0, 0⟩, ⟨1, 209, 2, 5387517, 6093272, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_95_45, Koala7000.Anchor25QCert.UpperLow7040.tailRank_95_45)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_95_45, Koala7000.Anchor25QCert.UpperLow7040.tailRank_95_45)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_95_45.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (531369, 84690991, 32601350, 15873923179)
  | 1 => (222651, 26800917, 10040261, 3805474959)
  | _ => (531369, 84690991, 32601350, 15873923179)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 32) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_273_95_45.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_207_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 32 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 32 5 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p32

namespace p33
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 13534⟩
  | 1 => ⟨239, 75, 34, 3200000, 225865⟩
  | _ => ⟨305, 100, 47, 3200000, 13534⟩
private def bonds : List AQInterval := [⟨0, 279, 3, 4319138, 5707570, 141960386945, 141461191999, 0⟩, ⟨1, 209, 2, 5707571, 6093272, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_95_45, Koala7000.Anchor25QCert.UpperLow7040.tailRank_95_45)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_95_45, Koala7000.Anchor25QCert.UpperLow7040.tailRank_95_45)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_95_45.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (529023, 84050533, 32453345, 15699078145)
  | 1 => (221364, 26534508, 9980608, 3750328296)
  | _ => (529023, 84050533, 32453345, 15699078145)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 33) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_272_95_45.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_206_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 33 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 33 5 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p33

namespace p34
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 66864⟩
  | 1 => ⟨239, 75, 34, 3200000, 225904⟩
  | _ => ⟨305, 100, 47, 3200000, 66864⟩
private def bonds : List AQInterval := [⟨0, 283, 3, 4450209, 5976603, 161944355875, 161430346874, 0⟩, ⟨1, 210, 2, 5976604, 6093272, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_95_45, Koala7000.Anchor25QCert.UpperLow7040.tailRank_95_45)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_95_45, Koala7000.Anchor25QCert.UpperLow7040.tailRank_95_45)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_95_45.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (526677, 83412421, 32305340, 15525511681)
  | 1 => (220077, 26269386, 9920955, 3695713164)
  | _ => (526677, 83412421, 32305340, 15525511681)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 34) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_271_95_45.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_205_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 34 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 34 5 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p34

namespace p35
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 6328⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 6328⟩
private def bonds : List AQInterval := [⟨0, 345, 4, 4581280, 5687110, 106492132656, 105264330756, 0⟩, ⟨1, 236, 2, 5687111, 6093272, 42537200286, 42373236507, 0⟩]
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
  | 0 => (baseRank_124_60, tailRank_124_60)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (baseRank_124_60, tailRank_124_60)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => rank_eq_124_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1141920, 233352145, 91539650, 55954995915)
  | 1 => (218790, 26005551, 9861302, 3641626989)
  | _ => (1141920, 233352145, 91539650, 55954995915)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 35) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_349_124_60.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_204_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 35 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 35 5 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p35

namespace p36
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 99868⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 99868⟩
private def bonds : List AQInterval := [⟨0, 351, 4, 4712351, 5978496, 45814698384, 44579025959, 0⟩, ⟨1, 245, 2, 5978497, 6093272, 32690785870, 32522320508, 0⟩]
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
  | 0 => (baseRank_124_60, tailRank_124_60)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (baseRank_124_60, tailRank_124_60)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => rank_eq_124_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1137955, 231968360, 91212690, 55472054950)
  | 1 => (217503, 25743003, 9801649, 3588067197)
  | _ => (1137955, 231968360, 91212690, 55472054950)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 36) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_348_124_60.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_203_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3100 6093272 (384, 129, 62, 4200000) 36 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 36 5 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p36

namespace p37
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 149532⟩
  | _ => ⟨384, 129, 62, 4200000, 149532⟩
private def bonds : List AQInterval := [⟨0, 355, 4, 4843422, 6093272, 0, 0, 0⟩]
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
  | 0 => (baseRank_124_60, tailRank_124_60)
  | _ => (baseRank_124_60, tailRank_124_60)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => rank_eq_124_60.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1133990, 230588540, 90885730, 54991877590)
  | _ => (1133990, 230588540, 90885730, 54991877590)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 37) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_347_124_60.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 37 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 37 5 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p37

namespace p38
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 223, 2, 4974493, 6093272, 76553214877, 76390823615, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 38 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 38 5 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p38

namespace p39
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 228, 2, 5105564, 6093272, 72444406106, 72279042505, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 39 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 39 5 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p39

namespace p40
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 229, 2, 5236635, 6093272, 57366009025, 57203674931, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 40 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 40 5 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p40

namespace p41
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 233, 2, 5367706, 6093272, 67605997386, 67437772209, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 41 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 41 5 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p41

namespace p42
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 237, 2, 5498777, 6093272, 60322791610, 60153176933, 0⟩]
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
  | 0 => (209781, 24194742, 9443731, 3277618344)
  | _ => (209781, 24194742, 9443731, 3277618344)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 42) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_197_70_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 42 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 42 5 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p42

namespace p43
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 238, 2, 5629848, 6093272, 45449194494, 45282570021, 0⟩]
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
  | 0 => (208494, 23941203, 9384078, 3227671161)
  | _ => (208494, 23941203, 9384078, 3227671161)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 43) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_196_70_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 43 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 43 5 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p43

namespace p44
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 240, 2, 5760919, 6093272, 33093994494, 32928902838, 0⟩]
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
  | 0 => (207207, 23688951, 9324425, 3178229769)
  | _ => (207207, 23688951, 9324425, 3178229769)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 44) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_195_70_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3100 6093272 (384, 129, 62, 4200000) 44 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 44 5 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p44

theorem choose (d : Nat) (hd : 5 - 2 ≤ d) (hdHi : d ≤ 44)
    (hLive : lamStartExact d 5 2901 3100 ≤ 6093272) (hReg : Regular d 5 2) : HasBook d 5 2 := by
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

end R5H2

end Koala7000.Anchor25QCert.RegularHigh7040

end BundlePiece3
