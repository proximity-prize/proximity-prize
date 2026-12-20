import ProximityPrize.SubmissionLower.FirstRated7040LateHighRegularBundle005
import ProximityPrize.SubmissionLower.FirstRated7040HighRouteCacheBundle000
import ProximityPrize.SubmissionLower.FirstRated7040LateHighRegularCacheBundle010
import ProximityPrize.SubmissionLower.FirstRated7040LateHighRegularCacheBundle011
import ProximityPrize.SubmissionLower.FirstRated7040LateHighRegularCacheBundle001
import ProximityPrize.SubmissionLower.FirstRated7040LateHighRegularCacheBundle002
import ProximityPrize.SubmissionLower.FirstRated7040LateHighRegularCacheBundle004
import ProximityPrize.SubmissionLower.FirstRated7040LateHighRegularCacheBundle005
import ProximityPrize.SubmissionLower.FirstRated7040LateHighRegularCacheBundle006
import ProximityPrize.SubmissionLower.FirstRated7040LateHighRegularCore
import ProximityPrize.SubmissionLower.FirstRated7040RegularHighCacheBundle003
import ProximityPrize.SubmissionLower.FirstRated7040RegularHighCacheBundle004
import ProximityPrize.SubmissionLower.FirstRated7040RegularTailCacheBundle001
import ProximityPrize.SubmissionLower.FirstRated7040RegularTailCacheBundle002
import ProximityPrize.SubmissionLower.FirstRated7040RegularTailCacheBundle005
import ProximityPrize.SubmissionLower.FirstRated7040TailLowCacheBundle000
import ProximityPrize.SubmissionLower.FirstRated7040TailLowCacheBundle001
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle000
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle001
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle002
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle003
import ProximityPrize.SubmissionLower.FirstRated7040LateHighRegularCacheBundle007
import ProximityPrize.SubmissionLower.FirstRated7040LateHighRegularCacheBundle009
import ProximityPrize.SubmissionLower.FirstRated7040RegularHighCacheBundle006
import ProximityPrize.SubmissionLower.FirstRated7040RegularHighCacheBundle008
import ProximityPrize.SubmissionLower.FirstRated7040RegularTailCacheBundle004
import ProximityPrize.SubmissionLower.FirstRated7040LateHighRegularCacheBundle003
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle004

section BundlePiece0

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.LateHighRegular7040

namespace R5H1

namespace p4
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 208628⟩
  | 2 => ⟨239, 75, 34, 3200000, 208471⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 250, 8, 517581, 1090565, 103966915415, 102140209204, 0⟩, ⟨1, 207, 6, 1090566, 1775131, 0, 0, 0⟩, ⟨2, 209, 3, 1775132, 6084920, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 4 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 4 5 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p4

namespace p5
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 139157⟩
  | 2 => ⟨239, 75, 34, 3200000, 41399⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 259, 8, 648652, 1276885, 46690550190, 44870949828, 0⟩, ⟨1, 216, 6, 1276886, 2018917, 0, 0, 0⟩, ⟨2, 222, 3, 2018918, 6084920, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 5 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 5 5 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p5

namespace p6
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 139185⟩
  | 1 => ⟨239, 75, 34, 3200000, 41447⟩
  | 2 => ⟨269, 73, 36, 3200000, 2342⟩
  | _ => ⟨239, 75, 34, 3200000, 139185⟩
private def bonds : List AQInterval := [⟨2, 222, 6, 779723, 1197830, 7818830194, 7035846944, 0⟩, ⟨0, 211, 6, 1197831, 1841273, 0, 0, 0⟩, ⟨1, 195, 2, 1841274, 6084920, 311644397386, 311445896195, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 2 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_68_35, Koala7000.Anchor25QCert.RegularTail7040.tailRank_68_35)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_68_35.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (257108, 34312613, 11658889, 5455437377)
  | 1 => (257108, 34312613, 11658889, 5455437377)
  | 2 => (281750, 41714925, 12477150, 7446874225)
  | _ => (257108, 34312613, 11658889, 5455437377)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 6) (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_233_70_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_233_70_33.symm
  | 2, _ => groupStats_263_68_35.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 6 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 6 5 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p6

namespace p7
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 208826⟩
  | 2 => ⟨239, 75, 34, 3200000, 208524⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 252, 7, 910794, 1563368, 4924585512, 3568055568, 0⟩, ⟨1, 203, 5, 1563369, 2488732, 10031092275, 9669480855, 0⟩, ⟨2, 218, 3, 2488733, 6084920, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_83_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_83_42)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_83_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_83_42)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_83_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (427119, 67746973, 23019276, 12800471383)
  | 1 => (255816, 34011577, 11598896, 5385295989)
  | 2 => (255816, 34011577, 11598896, 5385295989)
  | _ => (427119, 67746973, 23019276, 12800471383)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 7) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_277_83_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_232_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_232_70_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 7 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 7 5 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p7

namespace p8
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 8486⟩
  | 1 => ⟨239, 75, 34, 3200000, 208801⟩
  | 2 => ⟨239, 75, 34, 3200000, 208557⟩
  | 3 => ⟨269, 77, 38, 3200000, 2346⟩
  | _ => ⟨300, 93, 43, 3200000, 8486⟩
private def bonds : List AQInterval := [⟨3, 236, 6, 1041865, 1131386, 0, 0, 0⟩, ⟨0, 262, 7, 1131387, 1692527, 45066122342, 43997500768, 0⟩, ⟨1, 208, 5, 1692528, 2661058, 0, 0, 0⟩, ⟨2, 219, 3, 2661059, 6084920, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.TailLow7040.baseRank_77_38, Koala7000.Anchor25QCert.TailLow7040.tailRank_77_38)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.TailLow7040.rank_eq_77_38.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (361140, 55322540, 18072860, 10134431840)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_300_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.TailLow7040.groupStats_269_77_38.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_42)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 3 => (baseRank_72_37, tailRank_72_37)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_42)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 3, _ => rank_eq_72_37.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (503229, 84200923, 28729031, 16773437033)
  | 1 => (254524, 33711833, 11538903, 5315755381)
  | 2 => (254524, 33711833, 11538903, 5315755381)
  | 3 => (309394, 45788943, 14488608, 8128611363)
  | _ => (503229, 84200923, 28729031, 16773437033)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 8) (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_292_88_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_231_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_231_70_33.symm
  | 3, _ => groupStats_261_72_37.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 3101 3349 6084920 (384, 129, 62, 4200000) 8 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 8 5 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p8

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 272, 7, 1172936, 1768991, 38325602314, 36733765706, 0⟩, ⟨1, 219, 5, 1768992, 2567813, 0, 0, 0⟩, ⟨1, 200, 2, 2567814, 6084920, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_42)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_42)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (501208, 83610791, 28610910, 16601118489)
  | 1 => (253232, 33413381, 11478910, 5246812969)
  | _ => (501208, 83610791, 28610910, 16601118489)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_291_88_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_230_70_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 9 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 9 5 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 208591⟩
  | 2 => ⟨259, 70, 34, 3200000, 2329⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨2, 227, 5, 1304007, 1590427, 19771796379, 19370905779, 0⟩, ⟨0, 214, 5, 1590428, 2243981, 24642211635, 24246773433, 0⟩, ⟨0, 185, 2, 2243982, 4452747, 225871109669, 225606733511, 0⟩, ⟨1, 272, 4, 4452748, 6084920, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.TailLow7040.baseRank_70_34, Koala7000.Anchor25QCert.TailLow7040.tailRank_70_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.TailLow7040.rank_eq_70_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (291375, 42692265, 13265280, 7515886035)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.TailLow7040.groupStats_259_70_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (251940, 33116221, 11418917, 5178466169)
  | 1 => (251940, 33116221, 11418917, 5178466169)
  | 2 => (244035, 34243066, 10324457, 5789770954)
  | _ => (251940, 33116221, 11418917, 5178466169)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_229_70_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_229_70_33.symm
  | 2, _ => groupStats_249_65_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 10 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 5 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 208749⟩
  | 1 => ⟨239, 75, 34, 3200000, 208602⟩
  | 2 => ⟨309, 84, 41, 3200000, 1101⟩
  | 3 => ⟨309, 84, 41, 3200000, 2393⟩
  | _ => ⟨239, 75, 34, 3200000, 208749⟩
private def bonds : List AQInterval := [⟨2, 278, 6, 1435078, 1462392, 12327543197, 11509462765, 0⟩, ⟨3, 275, 6, 1462393, 2089832, 8513176441, 7708767101, 0⟩, ⟨0, 222, 5, 2089833, 3109445, 0, 0, 0⟩, ⟨1, 224, 3, 3109446, 6084920, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_84_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_84_41)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_84_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_84_41)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_84_41.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_84_41.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (495264, 86634086, 27077120, 18194899954)
  | 3 => (495264, 86634086, 27077120, 18194899954)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_309_84_41.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_309_84_41.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_79_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_79_40)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_79_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_79_40)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_79_40.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_79_40.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (250648, 32820353, 11358924, 5110712397)
  | 1 => (250648, 32820353, 11358924, 5110712397)
  | 2 => (425580, 71592560, 21894820, 14489764900)
  | 3 => (425580, 71592560, 21894820, 14489764900)
  | _ => (250648, 32820353, 11358924, 5110712397)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_228_70_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_228_70_33.symm
  | 2, _ => groupStats_298_79_40.symm
  | 3, _ => groupStats_298_79_40.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 3101 3349 6084920 (384, 129, 62, 4200000) 11 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 5 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨299, 85, 40, 3200000, 2384⟩
  | 1 => ⟨239, 75, 34, 3200000, 2384⟩
  | 2 => ⟨239, 75, 34, 3200000, 208967⟩
  | _ => ⟨299, 85, 40, 3200000, 2384⟩
private def bonds : List AQInterval := [⟨0, 272, 6, 1566149, 2469540, 8349086130, 7191243570, 0⟩, ⟨1, 181, 2, 2469541, 5622196, 203249449716, 202987880057, 0⟩, ⟨2, 277, 4, 5622197, 6084920, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_85_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_85_40)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_85_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_85_40)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_85_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (485645, 82625660, 26800265, 16817603450)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (485645, 82625660, 26800265, 16817603450)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.TailLow7040.groupStats_299_85_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_80_39, Koala7000.Anchor25QCert.UpperLow7040.tailRank_80_39)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_80_39, Koala7000.Anchor25QCert.UpperLow7040.tailRank_80_39)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_80_39.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (416640, 67885300, 21675720, 13254516940)
  | 1 => (249356, 32525777, 11298931, 5043549069)
  | 2 => (249356, 32525777, 11298931, 5043549069)
  | _ => (416640, 67885300, 21675720, 13254516940)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_287_80_39.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_227_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_227_70_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 12 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 5 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 8540⟩
  | 1 => ⟨239, 75, 34, 3200000, 209236⟩
  | _ => ⟨360, 122, 59, 4100000, 8540⟩
private def bonds : List AQInterval := [⟨0, 342, 8, 1697220, 2479823, 30617784000, 26956066410, 0⟩, ⟨1, 164, 2, 2479824, 6084920, 163084506000, 162947555292, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 13 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 5 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 4089⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 4089⟩
private def bonds : List AQInterval := [⟨0, 361, 8, 1828291, 2416047, 89931505965, 87027272712, 0⟩, ⟨1, 222, 4, 2416048, 3374266, 13376945305, 12902577680, 0⟩, ⟨1, 207, 2, 3374267, 6084920, 181048254304, 180789438981, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 14 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 5 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 5879⟩
  | 1 => ⟨239, 75, 34, 3200000, 2405⟩
  | _ => ⟨384, 129, 62, 4200000, 5879⟩
private def bonds : List AQInterval := [⟨0, 364, 8, 1959362, 2897668, 63493015824, 59126295312, 0⟩, ⟨1, 192, 2, 2897669, 6084920, 191769241320, 191603053944, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 15 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 5 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 18623⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 208492⟩
  | _ => ⟨360, 122, 59, 4100000, 18623⟩
private def bonds : List AQInterval := [⟨0, 342, 7, 2090433, 2737729, 139595503284, 137439489579, 0⟩, ⟨1, 233, 4, 2737730, 3813852, 0, 0, 0⟩, ⟨2, 242, 3, 3813853, 6084920, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 16 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 16 5 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 1500⟩
  | 1 => ⟨360, 122, 59, 4100000, 41327⟩
  | 2 => ⟨239, 75, 34, 3200000, 208767⟩
  | 3 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨384, 129, 62, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 364, 7, 2221504, 2302694, 232388032362, 229838113272, 0⟩, ⟨1, 343, 7, 2302695, 2971315, 0, 0, 0⟩, ⟨2, 229, 4, 2971316, 4297226, 0, 0, 0⟩, ⟨3, 251, 3, 4297227, 6084920, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 4 book 3101 3349 6084920 (384, 129, 62, 4200000) 17 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 5 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨274, 91, 43, 3200000, 1715⟩
  | 1 => ⟨239, 75, 34, 3200000, 1715⟩
  | _ => ⟨274, 91, 43, 3200000, 1715⟩
private def bonds : List AQInterval := [⟨0, 266, 5, 2352575, 3271032, 0, 0, 0⟩, ⟨1, 195, 2, 3271033, 5685896, 135093976910, 134840862789, 0⟩, ⟨1, 273, 3, 5685897, 6084920, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 18 5 1 bonds = true :=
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
private def bonds : List AQInterval := [⟨0, 220, 4, 2483646, 3974884, 35919107626, 35560378823, 0⟩, ⟨1, 233, 3, 3974885, 6084920, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 19 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 19 5 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 12596⟩
  | 1 => ⟨239, 75, 34, 3200000, 92975⟩
  | 2 => ⟨239, 75, 34, 3200000, 208611⟩
  | _ => ⟨384, 129, 62, 4200000, 12596⟩
private def bonds : List AQInterval := [⟨0, 372, 7, 2614717, 3239187, 0, 0, 0⟩, ⟨1, 233, 4, 3239188, 4453535, 0, 0, 0⟩, ⟨2, 246, 3, 4453536, 6084920, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 20 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 5 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 8568⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 208666⟩
  | _ => ⟨384, 129, 62, 4200000, 8568⟩
private def bonds : List AQInterval := [⟨0, 362, 6, 2745788, 3429808, 265829531951, 263712988780, 0⟩, ⟨1, 231, 3, 3429809, 4695208, 47858602610, 47615501248, 0⟩, ⟨2, 247, 3, 4695209, 6084920, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 21 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 5 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 41298⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 41298⟩
private def bonds : List AQInterval := [⟨0, 366, 6, 2876859, 3792948, 132219182934, 130135509378, 0⟩, ⟨1, 236, 3, 3792949, 5478672, 1784127028, 1429374649, 0⟩, ⟨1, 267, 3, 5478673, 6084920, 0, 0, 0⟩]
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
  | 0 => (1194368, 251893600, 95901197, 62535726624)
  | 1 => (236436, 29651077, 10699001, 4403821729)
  | _ => (1194368, 251893600, 95901197, 62535726624)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_362_124_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_217_70_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 22 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 5 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 92276⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 92276⟩
private def bonds : List AQInterval := [⟨0, 371, 6, 3007930, 3829672, 172518055714, 170380066603, 0⟩, ⟨1, 236, 3, 3829673, 5453252, 0, 0, 0⟩, ⟨1, 268, 3, 5453253, 6084920, 0, 0, 0⟩]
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
  | 0 => (1190400, 250457184, 95573868, 62015744032)
  | 1 => (235144, 29370713, 10639008, 4342982741)
  | _ => (1190400, 250457184, 95573868, 62015744032)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_361_124_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_216_70_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 23 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 5 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | 1 => ⟨239, 75, 34, 3200000, 208961⟩
  | 2 => ⟨239, 75, 34, 3200000, 209140⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 207, 3, 3139001, 3959584, 27199530464, 27009750172, 0⟩, ⟨1, 196, 2, 3959585, 5665468, 93388464840, 93243820272, 0⟩, ⟨2, 205, 2, 5665469, 6084920, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_66_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_66_30)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_66_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_66_30)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_66_30.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (176638, 19230602, 7492266, 2459782792)
  | 1 => (233852, 29091641, 10579015, 4282703189)
  | 2 => (233852, 29091641, 10579015, 4282703189)
  | _ => (176638, 19230602, 7492266, 2459782792)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_186_66_30.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_215_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_215_70_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 24 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 5 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | 1 => ⟨239, 75, 34, 3200000, 208950⟩
  | 2 => ⟨239, 75, 34, 3200000, 209208⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 211, 3, 3270072, 4173466, 14322726681, 14133042066, 0⟩, ⟨1, 199, 2, 4173467, 6009907, 83980461900, 83835817332, 0⟩, ⟨2, 205, 2, 6009908, 6084920, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_66_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_66_30)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_66_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_66_30)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_66_30.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (175491, 19017260, 7442170, 2420101180)
  | 1 => (232560, 28813861, 10519022, 4222980489)
  | 2 => (232560, 28813861, 10519022, 4222980489)
  | _ => (175491, 19017260, 7442170, 2420101180)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_185_66_30.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_214_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_214_70_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 25 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 5 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p25

namespace p26
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | 1 => ⟨239, 75, 34, 3200000, 208942⟩
  | 2 => ⟨239, 75, 34, 3200000, 209245⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 215, 3, 3401143, 4312378, 9780849595, 9505401176, 0⟩, ⟨1, 201, 2, 4312379, 6084920, 71577261900, 71434156104, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_66_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_66_30)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_66_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_66_30)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_66_30.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (174344, 18805065, 7392074, 2380845105)
  | 1 => (231268, 28537373, 10459029, 4163812057)
  | 2 => (231268, 28537373, 10459029, 4163812057)
  | _ => (174344, 18805065, 7392074, 2380845105)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 26) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_184_66_30.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_213_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_213_70_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 26 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 26 5 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p26

namespace p27
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 61735⟩
  | 1 => ⟨239, 75, 34, 3200000, 208610⟩
  | 2 => ⟨239, 75, 34, 3200000, 208957⟩
  | _ => ⟨384, 129, 62, 4200000, 61735⟩
private def bonds : List AQInterval := [⟨0, 360, 5, 3532214, 4388157, 289640348340, 287925061009, 0⟩, ⟨1, 245, 3, 4388158, 6084920, 0, 0, 0⟩]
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
  | 0 => (1174528, 244751200, 94264552, 59964422944)
  | 1 => (229976, 28262177, 10399036, 4105195309)
  | 2 => (229976, 28262177, 10399036, 4105195309)
  | _ => (1174528, 244751200, 94264552, 59964422944)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 27) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_357_124_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_212_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_212_70_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 27 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 27 5 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p27

namespace p28
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 231, 3, 3663285, 4614193, 23279415731, 23044572763, 0⟩, ⟨0, 211, 2, 4614194, 6084920, 80094501388, 79848210640, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 1 book 3101 3349 6084920 (384, 129, 62, 4200000) 28 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 28 5 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p28

namespace p29
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 139171⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 235, 3, 3794356, 4773094, 9042611349, 8807794980, 0⟩, ⟨1, 252, 3, 4773095, 6084920, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 29 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 29 5 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p29

namespace p30
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 62027⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 239, 3, 3925427, 4833733, 17564193911, 17321397445, 0⟩, ⟨1, 253, 3, 4833734, 6084920, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 30 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 30 5 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p30

namespace p31
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 12502⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 245, 3, 4056498, 4688369, 7324180955, 7077511357, 0⟩, ⟨1, 251, 3, 4688370, 6084920, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 31 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 31 5 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 18602⟩
  | 1 => ⟨239, 75, 34, 3200000, 209002⟩
  | _ => ⟨239, 75, 34, 3200000, 18602⟩
private def bonds : List AQInterval := [⟨0, 240, 3, 4187569, 5240818, 0, 0, 0⟩, ⟨1, 208, 2, 5240819, 6084920, 575670720, 444875100, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 32 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 32 5 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p32

namespace p33
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | 1 => ⟨239, 75, 34, 3200000, 209077⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 200, 2, 4318640, 5618643, 59276495886, 59148408600, 0⟩, ⟨1, 208, 2, 5618644, 6084920, 0, 0, 0⟩]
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
  | 0 => (166315, 17351816, 7041402, 2117774920)
  | 1 => (222224, 26638133, 10039078, 3764935481)
  | _ => (166315, 17351816, 7041402, 2117774920)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 33) (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_177_66_30.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_206_70_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 33 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 33 5 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p33

namespace p34
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | 1 => ⟨239, 75, 34, 3200000, 209117⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 203, 2, 4449711, 5908542, 55760769081, 55571027940, 0⟩, ⟨1, 209, 2, 5908543, 6084920, 0, 0, 0⟩]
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
  | 0 => (165168, 17148797, 6991306, 2081840557)
  | 1 => (220932, 26371981, 9979085, 3710108169)
  | _ => (165168, 17148797, 6991306, 2081840557)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 34) (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_176_66_30.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_205_70_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 34 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 34 5 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p34

namespace p35
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 92439⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 92439⟩
private def bonds : List AQInterval := [⟨0, 352, 4, 4580782, 5597828, 195813412704, 194529546861, 0⟩, ⟨1, 236, 2, 5597829, 6084920, 47673200286, 47508599322, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 35 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 35 5 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p35

namespace p36
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 61823⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 61823⟩
private def bonds : List AQInterval := [⟨0, 350, 4, 4711853, 5936788, 44348915520, 43120184640, 0⟩, ⟨1, 245, 2, 5936789, 6084920, 37970785870, 37801665458, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 36 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 36 5 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p36

namespace p37
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 138449⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 138449⟩
private def bonds : List AQInterval := [⟨0, 354, 4, 4842924, 6084920, 0, 0, 0⟩]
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
  | 0 => (1134848, 230764000, 90991262, 55033607584)
  | 1 => (217056, 25581277, 9799106, 3548801969)
  | _ => (1134848, 230764000, 90991262, 55033607584)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 37) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_347_124_61.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_202_70_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 37 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 37 5 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p37

namespace p38
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 207381⟩
  | _ => ⟨384, 129, 62, 4200000, 207381⟩
private def bonds : List AQInterval := [⟨0, 359, 4, 4973995, 6084920, 17800629840, 16540393437, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 1 book 3101 3349 6084920 (384, 129, 62, 4200000) 38 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 38 5 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p38

namespace p39
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 224, 2, 5105066, 6084920, 66393217809, 66233251026, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 1 book 3101 3349 6084920 (384, 129, 62, 4200000) 39 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 39 5 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p39

namespace p40
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 228, 2, 5236137, 6084920, 59657211949, 59495754431, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 1 book 3101 3349 6084920 (384, 129, 62, 4200000) 40 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 40 5 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p40

namespace p41
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 232, 2, 5367208, 6084920, 70252400286, 70084998090, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 1 book 3101 3349 6084920 (384, 129, 62, 4200000) 41 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 41 5 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p41

namespace p42
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 236, 2, 5498279, 6084920, 63084394494, 62915582154, 0⟩]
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
  | 0, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_197_70_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 3101 3349 6084920 (384, 129, 62, 4200000) 42 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 42 5 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p42

namespace p43
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 237, 2, 5629350, 6084920, 48079597386, 47913794703, 0⟩]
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
  | 0, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_196_70_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 3101 3349 6084920 (384, 129, 62, 4200000) 43 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 43 5 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p43

namespace p44
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 239, 2, 5760421, 6084920, 35676397386, 35512133475, 0⟩]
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
  | 0, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_195_70_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 3101 3349 6084920 (384, 129, 62, 4200000) 44 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 44 5 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p44

theorem choose (d : Nat) (hd : 5 - 1 ≤ d) (hdHi : d ≤ 44)
    (hLive : lamStartExact d 5 3101 3349 ≤ 6084920) (hReg : Regular d 5 1) : HasBook d 5 1 := by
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

end Koala7000.Anchor25QCert.LateHighRegular7040

end BundlePiece0

section BundlePiece1

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.LateHighRegular7040

namespace R5H2

namespace p3
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 208667⟩
  | 1 => ⟨239, 75, 34, 3200000, 208442⟩
  | 2 => ⟨269, 73, 36, 3200000, 2342⟩
  | _ => ⟨239, 75, 34, 3200000, 208667⟩
private def bonds : List AQInterval := [⟨2, 208, 6, 386510, 946779, 69832275548, 69297804373, 0⟩, ⟨0, 200, 6, 946780, 1620206, 0, 0, 0⟩, ⟨1, 208, 3, 1620207, 6084920, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 2 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_68_34, Koala7000.Anchor25QCert.RegularTail7040.tailRank_68_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_68_34.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (259974, 35086623, 11770198, 5647514301)
  | 1 => (259974, 35086623, 11770198, 5647514301)
  | 2 => (285425, 42688800, 12643155, 7704953550)
  | _ => (259974, 35086623, 11770198, 5647514301)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 3) (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_236_70_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_236_70_32.symm
  | 2, _ => groupStats_266_68_34.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 3 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 3 5 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p3

namespace p4
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 208601⟩
  | 2 => ⟨239, 75, 34, 3200000, 208297⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 255, 8, 517581, 1165676, 69269031216, 67446629712, 0⟩, ⟨1, 211, 6, 1165677, 1909640, 0, 0, 0⟩, ⟨2, 221, 3, 1909641, 6084920, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 4 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 4 5 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p4

namespace p5
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 208785⟩
  | 2 => ⟨239, 75, 34, 3200000, 208308⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 261, 8, 648652, 1293389, 11208231216, 9393032880, 0⟩, ⟨1, 205, 6, 1293390, 2065280, 0, 0, 0⟩, ⟨2, 223, 3, 2065281, 6084920, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 5 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 5 5 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p5

namespace p6
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 139275⟩
  | 2 => ⟨239, 75, 34, 3200000, 208346⟩
  | 3 => ⟨269, 73, 36, 3200000, 2342⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨3, 224, 6, 779723, 953049, 7818830194, 7035846944, 0⟩, ⟨0, 207, 6, 953050, 1486041, 0, 0, 0⟩, ⟨1, 213, 6, 1486042, 2312322, 0, 0, 0⟩, ⟨2, 225, 3, 2312323, 6084920, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_36, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_36)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_36.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (328301, 49983300, 15593243, 9139861878)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_269_73_36.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 3 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_68_34, Koala7000.Anchor25QCert.RegularTail7040.tailRank_68_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_68_34.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (256113, 34179288, 11591239, 5434288002)
  | 1 => (256113, 34179288, 11591239, 5434288002)
  | 2 => (256113, 34179288, 11591239, 5434288002)
  | 3 => (281750, 41714925, 12477150, 7446874225)
  | _ => (256113, 34179288, 11591239, 5434288002)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 6) (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_233_70_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_233_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_233_70_32.symm
  | 3, _ => groupStats_263_68_34.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 3101 3349 6084920 (384, 129, 62, 4200000) 6 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 6 5 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p6

namespace p7
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 208826⟩
  | 2 => ⟨239, 75, 34, 3200000, 208524⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 252, 7, 910794, 1563368, 4924585512, 3568055568, 0⟩, ⟨1, 203, 5, 1563369, 2488732, 0, 0, 0⟩, ⟨2, 218, 3, 2488733, 6084920, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 7 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 7 5 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p7

namespace p8
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 266, 7, 1041865, 1646872, 56968015630, 55373866198, 0⟩, ⟨1, 219, 5, 1646873, 2445461, 0, 0, 0⟩, ⟨1, 198, 2, 2445462, 6084920, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_41)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_41)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (501984, 83991768, 28621971, 16731866088)
  | 1 => (253539, 33580833, 11471933, 5295146571)
  | _ => (501984, 83991768, 28621971, 16731866088)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 8) (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_292_88_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_231_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 8 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 8 5 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p8

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 18596⟩
  | 1 => ⟨239, 75, 34, 3200000, 208642⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 18596⟩
private def bonds : List AQInterval := [⟨0, 268, 7, 1172936, 1767643, 6581602314, 4993703946, 0⟩, ⟨1, 219, 5, 1767644, 2585184, 0, 0, 0⟩, ⟨2, 200, 2, 2585185, 6084920, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 9 5 2 bonds = true :=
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
private def bonds : List AQInterval := [⟨0, 227, 5, 1304007, 2352770, 19771796379, 19370905779, 0⟩, ⟨1, 180, 1, 2352771, 6084920, 366902209638, 366781117095, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 10 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 5 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨299, 85, 40, 3200000, 2384⟩
  | 1 => ⟨239, 75, 34, 3200000, 2384⟩
  | _ => ⟨299, 85, 40, 3200000, 2384⟩
private def bonds : List AQInterval := [⟨0, 267, 6, 1435078, 2444823, 10190031037, 9407088281, 0⟩, ⟨1, 165, 1, 2444824, 6084920, 313900631685, 313794867312, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_80_38, Koala7000.Anchor25QCert.RegularTail7040.tailRank_80_38)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_80_38, Koala7000.Anchor25QCert.RegularTail7040.tailRank_80_38)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_80_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (417573, 68246633, 21706009, 13369912127)
  | 1 => (249678, 32692803, 11292974, 5090897097)
  | _ => (417573, 68246633, 21706009, 13369912127)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_288_80_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_228_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 11 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 5 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 2395⟩
  | 1 => ⟨239, 75, 34, 3200000, 208706⟩
  | 2 => ⟨346, 104, 50, 4100000, 18605⟩
  | _ => ⟨239, 75, 34, 3200000, 2395⟩
private def bonds : List AQInterval := [⟨2, 313, 7, 1566149, 2409723, 111952907675, 109642513771, 0⟩, ⟨0, 205, 3, 2409724, 4517929, 119897037726, 119658940152, 0⟩, ⟨1, 267, 4, 4517930, 6084920, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_104_50, Koala7000.Anchor25QCert.HighRoute7040.tailRank_104_50)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_104_50.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (827475, 164010220, 55881465, 38701983760)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_346_104_50.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 2 => (Koala7000.Anchor25QCert.RegularHigh7040.baseRank_99_48, Koala7000.Anchor25QCert.RegularHigh7040.tailRank_99_48)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularHigh7040.rank_eq_99_48.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (248391, 32399367, 11233321, 5023993689)
  | 1 => (248391, 32399367, 11233321, 5023993689)
  | 2 => (727454, 138947536, 46788532, 31635166654)
  | _ => (248391, 32399367, 11233321, 5023993689)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_227_70_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_227_70_32.symm
  | 2, _ => groupStats_334_99_48.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 12 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 5 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 8538⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨360, 122, 59, 4100000, 8538⟩
private def bonds : List AQInterval := [⟨0, 344, 8, 1697220, 2278223, 9252684000, 5593035177, 0⟩, ⟨1, 226, 4, 2278224, 3226216, 42027983229, 41698510944, 0⟩, ⟨1, 206, 2, 3226217, 6084920, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 13 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 5 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 12585⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 12585⟩
private def bonds : List AQInterval := [⟨0, 362, 8, 1828291, 2438969, 72644272467, 69728374560, 0⟩, ⟨1, 223, 4, 2438970, 3399387, 3597435296, 3124280942, 0⟩, ⟨1, 207, 2, 3399388, 6084920, 170449009816, 170191509462, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 14 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 5 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 5879⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 208666⟩
  | _ => ⟨384, 129, 62, 4200000, 5879⟩
private def bonds : List AQInterval := [⟨0, 364, 8, 1959362, 2595793, 28565815824, 24202396764, 0⟩, ⟨1, 232, 4, 2595794, 3620654, 0, 0, 0⟩, ⟨2, 229, 3, 3620655, 6084920, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 15 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 5 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 27692⟩
  | 1 => ⟨239, 75, 34, 3200000, 208606⟩
  | 2 => ⟨239, 75, 34, 3200000, 61989⟩
  | _ => ⟨360, 122, 59, 4100000, 27692⟩
private def bonds : List AQInterval := [⟨0, 343, 7, 2090433, 2700219, 132522977166, 130357279440, 0⟩, ⟨1, 232, 4, 2700220, 3747983, 0, 0, 0⟩, ⟨2, 242, 3, 3747984, 6084920, 45023368134, 44766931542, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 16 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 16 5 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 8547⟩
  | 1 => ⟨239, 75, 34, 3200000, 1715⟩
  | _ => ⟨360, 122, 59, 4100000, 8547⟩
private def bonds : List AQInterval := [⟨0, 343, 7, 2221504, 3064165, 0, 0, 0⟩, ⟨1, 189, 2, 3064166, 4930478, 159494056020, 159337708686, 0⟩, ⟨1, 242, 3, 4930479, 6084920, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 17 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 5 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨274, 91, 43, 3200000, 1715⟩
  | 1 => ⟨239, 75, 34, 3200000, 1715⟩
  | _ => ⟨274, 91, 43, 3200000, 1715⟩
private def bonds : List AQInterval := [⟨0, 271, 5, 2352575, 3258087, 2596694346, 1919227344, 0⟩, ⟨1, 195, 2, 3258088, 5613979, 138529157338, 138275617040, 0⟩, ⟨1, 272, 3, 5613980, 6084920, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 18 5 2 bonds = true :=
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
private def bonds : List AQInterval := [⟨0, 222, 4, 2483646, 4002339, 30068932505, 29545282775, 0⟩, ⟨1, 234, 3, 4002340, 6084920, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 19 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 19 5 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 12595⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 208625⟩
  | _ => ⟨384, 129, 62, 4200000, 12595⟩
private def bonds : List AQInterval := [⟨0, 373, 7, 2614717, 3260109, 0, 0, 0⟩, ⟨1, 227, 3, 3260110, 4498942, 54319406975, 54077236975, 0⟩, ⟨2, 246, 3, 4498943, 6084920, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 20 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 5 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 5883⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 208795⟩
  | _ => ⟨384, 129, 62, 4200000, 5883⟩
private def bonds : List AQInterval := [⟨0, 361, 6, 2745788, 3638403, 240520357428, 238416320948, 0⟩, ⟨1, 232, 3, 3638404, 5247855, 5461183458, 5105974894, 0⟩, ⟨2, 249, 3, 5247856, 6084920, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 21 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 5 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 61686⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 61686⟩
private def bonds : List AQInterval := [⟨0, 367, 6, 2876859, 3781968, 123949357428, 121856339683, 0⟩, ⟨1, 236, 3, 3781969, 5460345, 0, 0, 0⟩, ⟨1, 268, 3, 5460346, 6084920, 0, 0, 0⟩]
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
  | 0 => (1193465, 251702165, 95790130, 62488324665)
  | 1 => (235521, 29535792, 10636791, 4386742074)
  | _ => (1193465, 251702165, 95790130, 62488324665)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_362_124_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_217_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 22 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 5 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | 1 => ⟨239, 75, 34, 3200000, 208980⟩
  | 2 => ⟨239, 75, 34, 3200000, 209090⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 204, 3, 3007930, 3790086, 28530962035, 28253187431, 0⟩, ⟨1, 193, 2, 3790087, 5413255, 98284467780, 98140382982, 0⟩, ⟨2, 205, 2, 5413256, 6084920, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 23 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 5 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | 1 => ⟨239, 75, 34, 3200000, 208955⟩
  | 2 => ⟨239, 75, 34, 3200000, 209169⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 209, 3, 3139001, 4020502, 19994033510, 19717318019, 0⟩, ⟨1, 197, 2, 4020503, 5810454, 91823661900, 91678044285, 0⟩, ⟨2, 205, 2, 5810455, 6084920, 0, 0, 0⟩]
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
  | 0 => (175560, 19112575, 7424380, 2444727815)
  | 1 => (232947, 28978521, 10517485, 4266092259)
  | 2 => (232947, 28978521, 10517485, 4266092259)
  | _ => (175560, 19112575, 7424380, 2444727815)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_186_66_29.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_215_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_215_70_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 24 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 5 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | 1 => ⟨239, 75, 34, 3200000, 208949⟩
  | 2 => ⟨239, 75, 34, 3200000, 209190⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 213, 3, 3270072, 4167416, 8313119170, 8121198254, 0⟩, ⟨1, 199, 2, 4167417, 6006726, 79468461900, 79324377102, 0⟩, ⟨2, 206, 2, 6006727, 6084920, 0, 0, 0⟩]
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
  | 0 => (174420, 18900535, 7374725, 2405288375)
  | 1 => (231660, 28701816, 10457832, 4206600684)
  | 2 => (231660, 28701816, 10457832, 4206600684)
  | _ => (174420, 18900535, 7374725, 2405288375)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_185_66_29.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_214_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_214_70_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 25 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 5 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p25

namespace p26
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 41506⟩
  | 1 => ⟨239, 75, 34, 3200000, 208943⟩
  | 2 => ⟨239, 75, 34, 3200000, 209198⟩
  | _ => ⟨210, 71, 31, 3200000, 41506⟩
private def bonds : List AQInterval := [⟨0, 206, 3, 3401143, 4227210, 0, 0, 0⟩, ⟨1, 200, 2, 4227211, 6045790, 82415658960, 82270041345, 0⟩, ⟨2, 206, 2, 6045791, 6084920, 0, 0, 0⟩]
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
  | 0 => (173280, 18689635, 7325070, 2366271875)
  | 1 => (230373, 28426398, 10398179, 4147661232)
  | 2 => (230373, 28426398, 10398179, 4147661232)
  | _ => (173280, 18689635, 7325070, 2366271875)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 26) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_184_66_29.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_213_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_213_70_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 26 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 26 5 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p26

namespace p27
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 61730⟩
  | 1 => ⟨239, 75, 34, 3200000, 208590⟩
  | _ => ⟨384, 129, 62, 4200000, 61730⟩
private def bonds : List AQInterval := [⟨0, 361, 5, 3532214, 4442600, 285578926996, 283855549996, 0⟩, ⟨1, 247, 3, 4442601, 6084920, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 27 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 27 5 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p27

namespace p28
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 231, 3, 3663285, 4620341, 15951415731, 15717481893, 0⟩, ⟨0, 212, 2, 4620342, 6084920, 81282835440, 81128020923, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 1 book 3101 3349 6084920 (384, 129, 62, 4200000) 28 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 28 5 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p28

namespace p29
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 62026⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 236, 3, 3794356, 4763700, 3932206975, 3696288137, 0⟩, ⟨1, 252, 3, 4763701, 6084920, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 29 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 29 5 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p29

namespace p30
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 208792⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 239, 3, 3925427, 4759237, 9980193911, 9738338335, 0⟩, ⟨1, 241, 3, 4759238, 6084920, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 30 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 30 5 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p30

namespace p31
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 18593⟩
  | 1 => ⟨239, 75, 34, 3200000, 139377⟩
  | _ => ⟨239, 75, 34, 3200000, 18593⟩
private def bonds : List AQInterval := [⟨0, 243, 3, 4056498, 5274072, 0, 0, 0⟩, ⟨1, 243, 3, 5274073, 6084920, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 31 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 31 5 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | 1 => ⟨239, 75, 34, 3200000, 209013⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 197, 2, 4187569, 5387516, 61612498454, 61485140854, 0⟩, ⟨1, 209, 2, 5387517, 6084920, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 32 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 32 5 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p32

namespace p33
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | 1 => ⟨239, 75, 34, 3200000, 209077⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 201, 2, 4318640, 5707570, 55225293327, 55096692720, 0⟩, ⟨1, 209, 2, 5707571, 6084920, 0, 0, 0⟩]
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
  | 0 => (165300, 17245255, 6977485, 2104807175)
  | 1 => (221364, 26534508, 9980608, 3750328296)
  | _ => (165300, 17245255, 6977485, 2104807175)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 33) (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_177_66_29.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_206_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 33 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 33 5 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p33

namespace p34
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | 1 => ⟨239, 75, 34, 3200000, 209113⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 204, 2, 4449711, 5976603, 47836588690, 47647830642, 0⟩, ⟨1, 210, 2, 5976604, 6084920, 0, 0, 0⟩]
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
  | 0 => (164160, 17043475, 6927830, 2069092115)
  | 1 => (220077, 26269386, 9920955, 3695713164)
  | _ => (164160, 17043475, 6927830, 2069092115)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 34) (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_176_66_29.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_205_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 34 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 34 5 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p34

namespace p35
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 138391⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 138391⟩
private def bonds : List AQInterval := [⟨0, 353, 4, 4580782, 5687110, 196825595568, 195534831056, 0⟩, ⟨1, 236, 2, 5687111, 6084920, 42537200286, 42373236507, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 35 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 35 5 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p35

namespace p36
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 92470⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 92470⟩
private def bonds : List AQInterval := [⟨0, 351, 4, 4711853, 5978496, 45814698384, 44579025959, 0⟩, ⟨1, 245, 2, 5978497, 6084920, 32690785870, 32522320508, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 36 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 36 5 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p36

namespace p37
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 138437⟩
  | _ => ⟨384, 129, 62, 4200000, 138437⟩
private def bonds : List AQInterval := [⟨0, 355, 4, 4842924, 6084920, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 1 book 3101 3349 6084920 (384, 129, 62, 4200000) 37 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 37 5 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p37

namespace p38
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 207381⟩
  | _ => ⟨384, 129, 62, 4200000, 207381⟩
private def bonds : List AQInterval := [⟨0, 359, 4, 4973995, 6084920, 7720629840, 6461346237, 0⟩]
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
  | 0 => (1130025, 229212685, 90558770, 54514455905)
  | _ => (1130025, 229212685, 90558770, 54514455905)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 38) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_346_124_60.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 3101 3349 6084920 (384, 129, 62, 4200000) 38 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 38 5 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p38

namespace p39
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 225, 2, 5105066, 6084920, 64198014877, 64037156432, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 1 book 3101 3349 6084920 (384, 129, 62, 4200000) 39 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 39 5 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p39

namespace p40
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 229, 2, 5236137, 6084920, 57366009025, 57203674931, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 1 book 3101 3349 6084920 (384, 129, 62, 4200000) 40 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 40 5 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p40

namespace p41
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 233, 2, 5367208, 6084920, 67605997386, 67437772209, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 1 book 3101 3349 6084920 (384, 129, 62, 4200000) 41 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 41 5 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p41

namespace p42
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 237, 2, 5498279, 6084920, 60322791610, 60153176933, 0⟩]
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
  | 0, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_197_70_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 3101 3349 6084920 (384, 129, 62, 4200000) 42 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 42 5 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p42

namespace p43
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 238, 2, 5629350, 6084920, 45449194494, 45282570021, 0⟩]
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
  | 0, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_196_70_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 3101 3349 6084920 (384, 129, 62, 4200000) 43 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 43 5 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p43

namespace p44
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 240, 2, 5760421, 6084920, 33093994494, 32928902838, 0⟩]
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
  | 0, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_195_70_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 3101 3349 6084920 (384, 129, 62, 4200000) 44 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 44 5 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p44

theorem choose (d : Nat) (hd : 5 - 2 ≤ d) (hdHi : d ≤ 44)
    (hLive : lamStartExact d 5 3101 3349 ≤ 6084920) (hReg : Regular d 5 2) : HasBook d 5 2 := by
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

end Koala7000.Anchor25QCert.LateHighRegular7040

end BundlePiece1

section BundlePiece2

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.LateHighRegular7040

namespace R6H1

namespace p5
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 61825⟩
  | 1 => ⟨239, 75, 34, 3200000, 208598⟩
  | 2 => ⟨239, 75, 34, 3200000, 208471⟩
  | _ => ⟨300, 93, 43, 3200000, 61825⟩
private def bonds : List AQInterval := [⟨0, 249, 7, 645302, 1356468, 0, 0, 0⟩, ⟨1, 210, 5, 1356469, 2253067, 0, 0, 0⟩, ⟨2, 217, 3, 2253068, 6084920, 0, 0, 0⟩]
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
  | 0, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_295_87_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_234_69_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_234_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 5 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 5 6 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p5

namespace p6
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 62041⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨269, 73, 36, 3200000, 2342⟩
  | _ => ⟨239, 75, 34, 3200000, 62041⟩
private def bonds : List AQInterval := [⟨2, 210, 5, 776373, 1025518, 13646358495, 12992987805, 0⟩, ⟨0, 198, 5, 1025519, 1729667, 24645418924, 24252874058, 0⟩, ⟨1, 195, 3, 1729668, 3256358, 125934120328, 125563965590, 0⟩, ⟨1, 248, 3, 3256359, 6084920, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | 2 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_67_35, Koala7000.Anchor25QCert.RegularTail7040.tailRank_67_35)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_67_35.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (250971, 33435124, 11229299, 5313014556)
  | 1 => (250971, 33435124, 11229299, 5313014556)
  | 2 => (274295, 40546275, 11970210, 7235111345)
  | _ => (250971, 33435124, 11229299, 5313014556)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 6) (b.w - 6) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_233_69_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_233_69_33.symm
  | 2, _ => groupStats_263_67_35.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 6 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 6 6 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p6

namespace p7
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 208759⟩
  | 2 => ⟨239, 75, 34, 3200000, 208546⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 205, 5, 907444, 1004894, 30376568275, 29963204729, 0⟩, ⟨0, 207, 5, 1004895, 1679917, 31688111625, 31093295259, 0⟩, ⟨1, 210, 5, 1679918, 2683752, 0, 0, 0⟩, ⟨2, 220, 3, 2683753, 6084920, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 7 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 7 6 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p7

namespace p8
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 8445⟩
  | 2 => ⟨239, 75, 34, 3200000, 208562⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 206, 5, 1038515, 1830428, 1787112637, 1196005864, 0⟩, ⟨1, 215, 5, 1830429, 2857462, 0, 0, 0⟩, ⟨2, 222, 3, 2857463, 6084920, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 8 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 8 6 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p8

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 139030⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 269, 6, 1169586, 1986856, 43464766286, 42099018077, 0⟩, ⟨1, 213, 4, 1986857, 3053389, 0, 0, 0⟩, ⟨2, 235, 3, 3053390, 6084920, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 9 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 9 6 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 41359⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 41359⟩
private def bonds : List AQInterval := [⟨0, 264, 6, 1300657, 2034730, 946973412, 0, 0⟩, ⟨1, 221, 4, 2034731, 3021288, 11237588996, 10914226144, 0⟩, ⟨1, 205, 2, 3021289, 6084920, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_87_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_87_42)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_87_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_87_42)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_87_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (489555, 81306679, 27645173, 16083247559)
  | 1 => (245939, 32270216, 10998847, 5043332064)
  | _ => (489555, 81306679, 27645173, 16083247559)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 6) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_290_87_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_229_69_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 10 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 6 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 1500⟩
  | 1 => ⟨284, 88, 43, 2000000, 12530⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨384, 129, 62, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 348, 8, 1431728, 1602445, 6074815824, 1713522699, 0⟩, ⟨1, 245, 5, 1602446, 2458096, 31346391069, 30701422884, 0⟩, ⟨2, 195, 2, 2458097, 4729728, 222860414877, 222679872378, 0⟩, ⟨2, 249, 3, 4729729, 6084920, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_43.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1373022, 306366690, 114703302, 80603311488)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1373022, 306366690, 114703302, 80603311488)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_284_88_43.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_123_61, tailRank_123_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_82_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_82_42)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | _ => (baseRank_123_61, tailRank_123_61)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => rank_eq_123_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_82_42.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1220625, 263909541, 97345332, 67388803377)
  | 1 => (411012, 64269723, 21883463, 11969461035)
  | 2 => (244681, 31982134, 10941234, 4977361286)
  | _ => (1220625, 263909541, 97345332, 67388803377)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_373_123_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_273_82_42.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_228_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 11 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 6 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 3998⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 3998⟩
private def bonds : List AQInterval := [⟨0, 279, 6, 1562799, 2224187, 1836018688, 255209549, 0⟩, ⟨1, 222, 4, 2224188, 3220196, 0, 0, 0⟩, ⟨1, 210, 2, 3220197, 6084920, 189916874266, 189656958680, 0⟩]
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
  | 0, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_293_94_46.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_227_69_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 12 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 6 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 5852⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 208679⟩
  | _ => ⟨360, 122, 59, 4100000, 5852⟩
private def bonds : List AQInterval := [⟨0, 335, 7, 1693870, 2557427, 48863936000, 45657795760, 0⟩, ⟨1, 215, 3, 2557428, 3965510, 82911406975, 82665689780, 0⟩, ⟨2, 234, 3, 3965511, 6084920, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 13 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 6 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 62051⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨384, 129, 62, 4200000, 1572⟩
  | _ => ⟨239, 75, 34, 3200000, 62051⟩
private def bonds : List AQInterval := [⟨2, 356, 7, 1824941, 2077708, 176876457208, 174262249129, 0⟩, ⟨0, 214, 4, 2077709, 2912364, 892029758, 586132921, 0⟩, ⟨1, 201, 2, 2912365, 5284693, 186630014877, 186453967212, 0⟩, ⟨1, 254, 3, 5284694, 6084920, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (1373022, 306366690, 114703302, 80603311488)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | 2 => (baseRank_123_61, tailRank_123_61)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | 2, _ => rank_eq_123_61.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (240907, 31125436, 10768395, 4782888324)
  | 1 => (240907, 31125436, 10768395, 4782888324)
  | 2 => (1208907, 259550445, 96386409, 65767211853)
  | _ => (240907, 31125436, 10768395, 4782888324)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 6) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_225_69_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_225_69_33.symm
  | 2, _ => groupStats_370_123_61.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 14 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 6 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 12587⟩
  | 1 => ⟨239, 75, 34, 3200000, 208788⟩
  | 2 => ⟨239, 75, 34, 3200000, 208498⟩
  | _ => ⟨384, 129, 62, 4200000, 12587⟩
private def bonds : List AQInterval := [⟨0, 355, 7, 1956012, 2754694, 121177188846, 117350105670, 0⟩, ⟨1, 223, 4, 2754695, 4016053, 0, 0, 0⟩, ⟨2, 245, 3, 4016054, 6084920, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 15 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 6 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 4089⟩
  | 1 => ⟨239, 75, 34, 3200000, 12521⟩
  | 2 => ⟨239, 75, 34, 3200000, 208541⟩
  | _ => ⟨384, 129, 62, 4200000, 4089⟩
private def bonds : List AQInterval := [⟨0, 361, 7, 2087083, 2922762, 0, 0, 0⟩, ⟨1, 220, 4, 2922763, 4217356, 0, 0, 0⟩, ⟨2, 246, 3, 4217357, 6084920, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 16 6 1 bonds = true :=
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
private def bonds : List AQInterval := [⟨0, 341, 6, 2218154, 2859569, 168878373894, 166985756985, 0⟩, ⟨1, 218, 3, 2859570, 4068725, 66745006975, 66501295424, 0⟩, ⟨1, 215, 2, 4068726, 6084920, 119596409025, 119426354472, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 17 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 6 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 41298⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 208578⟩
  | _ => ⟨360, 122, 59, 4100000, 41298⟩
private def bonds : List AQInterval := [⟨0, 340, 6, 2349225, 3204576, 31651530400, 29834333963, 0⟩, ⟨1, 223, 3, 3204577, 4580154, 25301505393, 24943835389, 0⟩, ⟨2, 250, 3, 4580155, 6084920, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 18 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 18 6 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 27681⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 208528⟩
  | _ => ⟨384, 129, 62, 4200000, 27681⟩
private def bonds : List AQInterval := [⟨0, 362, 6, 2480296, 3166739, 283876629217, 281638194739, 0⟩, ⟨1, 224, 3, 3166740, 4471529, 34540206975, 34300490832, 0⟩, ⟨2, 251, 3, 4471530, 6084920, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 19 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 19 6 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 1500⟩
  | 1 => ⟨284, 88, 43, 2000000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨384, 129, 62, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 363, 6, 2611367, 2704399, 136263554592, 134088846951, 0⟩, ⟨1, 268, 4, 2704400, 3659613, 14906684740, 14381567282, 0⟩, ⟨2, 209, 2, 3659614, 5813367, 138322814877, 138152760324, 0⟩, ⟨2, 261, 3, 5813368, 6084920, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_43.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1373022, 306366690, 114703302, 80603311488)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1373022, 306366690, 114703302, 80603311488)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_284_88_43.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_123_61, tailRank_123_61)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_82_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_82_42)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | _ => (baseRank_123_61, tailRank_123_61)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => rank_eq_123_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_82_42.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1185471, 250937715, 94468563, 62601965223)
  | 1 => (395136, 59999079, 21018158, 10820551959)
  | 2 => (233359, 29446006, 10422717, 4409193134)
  | _ => (1185471, 250937715, 94468563, 62601965223)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_364_123_61.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_264_82_42.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_219_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 20 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 6 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 208787⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 270, 4, 2742438, 3670215, 17550668757, 17018681214, 0⟩, ⟨1, 223, 3, 3670216, 5484008, 0, 0, 0⟩, ⟨2, 262, 3, 5484009, 6084920, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 21 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 6 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 8545⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 208694⟩
  | _ => ⟨360, 122, 59, 4100000, 8545⟩
private def bonds : List AQInterval := [⟨0, 339, 5, 2873509, 3829990, 197718739039, 196206492197, 0⟩, ⟨1, 209, 2, 3829991, 5684748, 120866820744, 120701261025, 0⟩, ⟨2, 262, 3, 5684749, 6084920, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 22 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 6 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 139455⟩
  | 1 => ⟨239, 75, 34, 3200000, 208914⟩
  | 2 => ⟨217, 80, 36, 3200000, 1010⟩
  | _ => ⟨239, 75, 34, 3200000, 139455⟩
private def bonds : List AQInterval := [⟨2, 209, 3, 3004580, 3571594, 41817002900, 41574766204, 0⟩, ⟨0, 188, 2, 3571595, 4801249, 99638070720, 99494985171, 0⟩, ⟨1, 208, 2, 4801250, 6084920, 31113253080, 30971665809, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (baseRank_80_36, tailRank_80_36)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => rank_eq_80_36.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (296370, 37848225, 15217212, 5657636145)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => groupStats_217_80_36.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | 2 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_74_35, Koala7000.Anchor25QCert.RegularTail7040.tailRank_74_35)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_74_35.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (229585, 28623274, 10249878, 4229835042)
  | 1 => (229585, 28623274, 10249878, 4229835042)
  | 2 => (227520, 26104920, 10824900, 3495796440)
  | _ => (229585, 28623274, 10249878, 4229835042)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 6) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_216_69_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_216_69_33.symm
  | 2, _ => groupStats_194_74_35.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 23 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 6 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 18633⟩
  | 1 => ⟨239, 75, 34, 3200000, 208594⟩
  | 2 => ⟨239, 75, 34, 3200000, 208880⟩
  | _ => ⟨384, 129, 62, 4200000, 18633⟩
private def bonds : List AQInterval := [⟨0, 361, 5, 3135651, 4036777, 343799114749, 341985972476, 0⟩, ⟨1, 240, 3, 4036778, 5770461, 0, 0, 0⟩, ⟨2, 253, 3, 5770462, 6084920, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 24 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 6 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 27707⟩
  | 1 => ⟨239, 75, 34, 3200000, 62020⟩
  | 2 => ⟨239, 75, 34, 3200000, 208930⟩
  | _ => ⟨384, 129, 62, 4200000, 27707⟩
private def bonds : List AQInterval := [⟨0, 359, 5, 3266722, 4212145, 187975063071, 186235533729, 0⟩, ⟨1, 244, 3, 4212146, 5999851, 0, 0, 0⟩, ⟨2, 254, 3, 5999852, 6084920, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 25 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 6 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p25

namespace p26
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 61699⟩
  | 1 => ⟨239, 75, 34, 3200000, 208794⟩
  | 2 => ⟨239, 75, 34, 3200000, 139391⟩
  | _ => ⟨384, 129, 62, 4200000, 61699⟩
private def bonds : List AQInterval := [⟨0, 363, 5, 3397793, 4288845, 219567378149, 217791148539, 0⟩, ⟨1, 233, 3, 4288846, 6060560, 0, 0, 0⟩, ⟨2, 255, 3, 6060561, 6084920, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 26 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 26 6 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p26

namespace p27
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 3924⟩
  | 1 => ⟨239, 75, 34, 3200000, 41481⟩
  | _ => ⟨239, 75, 34, 3200000, 3924⟩
private def bonds : List AQInterval := [⟨0, 233, 3, 3528864, 4727512, 7148193911, 6906689680, 0⟩, ⟨1, 244, 3, 4727513, 6084920, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 27 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 27 6 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p27

namespace p28
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 92296⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 92296⟩
private def bonds : List AQInterval := [⟨0, 370, 5, 3659935, 4762980, 0, 0, 0⟩, ⟨1, 228, 2, 4762981, 6084920, 84905194494, 84733675011, 0⟩]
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
  | 0 => (1154223, 239672811, 91911435, 58540803279)
  | 1 => (223295, 27277214, 9961813, 3941765622)
  | _ => (1154223, 239672811, 91911435, 58540803279)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 28) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_356_123_61.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_211_69_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 28 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 28 6 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p28

namespace p29
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 12605⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 12605⟩
private def bonds : List AQInterval := [⟨0, 367, 5, 3791006, 4535428, 0, 0, 0⟩, ⟨1, 223, 2, 4535429, 6084920, 88678003193, 88509469150, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 29 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 29 6 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p29

namespace p30
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 1500⟩
  | 1 => ⟨384, 129, 62, 4200000, 138375⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 375, 5, 3922077, 4117582, 0, 0, 0⟩, ⟨1, 344, 4, 4117583, 5455255, 310884944160, 309562989343, 0⟩, ⟨2, 238, 2, 5455256, 6084920, 42322788735, 42154265808, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 30 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 30 6 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p30

namespace p31
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 92438⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨360, 122, 59, 4100000, 92438⟩
private def bonds : List AQInterval := [⟨0, 337, 4, 4053148, 5220259, 170692435619, 169538748061, 0⟩, ⟨1, 217, 2, 5220260, 6084920, 2889244260, 2747656989, 0⟩]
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
  | 0 => (946832, 182202502, 71047564, 41172885090)
  | 1 => (219521, 26484674, 9788974, 3775329706)
  | _ => (946832, 182202502, 71047564, 41172885090)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 31) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_329_116_58.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_208_69_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 31 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 31 6 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | 1 => ⟨239, 75, 34, 3200000, 208949⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 198, 2, 4184219, 5333609, 47807695886, 47681031448, 0⟩, ⟨1, 212, 2, 5333610, 6084920, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 32 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 32 6 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p32

namespace p33
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | 1 => ⟨239, 75, 34, 3200000, 209015⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 202, 2, 4315290, 5664192, 41250890778, 41123011917, 0⟩, ⟨1, 212, 2, 5664193, 6084920, 0, 0, 0⟩]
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
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_206_69_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 33 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 33 6 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p33

namespace p34
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 61765⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 61765⟩
private def bonds : List AQInterval := [⟨0, 355, 4, 4446361, 5667958, 176631892762, 175302223044, 0⟩, ⟨1, 241, 2, 5667959, 6084920, 32508385870, 32339943137, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 34 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 34 6 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p34

namespace p35
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 92383⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 92383⟩
private def bonds : List AQInterval := [⟨0, 359, 4, 4577432, 5901274, 94605892762, 93283976454, 0⟩, ⟨1, 242, 2, 5901275, 6084920, 17733988735, 17568516356, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 35 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 35 6 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p35

namespace p36
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 138306⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 138306⟩
private def bonds : List AQInterval := [⟨0, 363, 4, 4708503, 6084920, 12579892762, 11265729864, 0⟩]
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
  | 0 => (1122975, 228657891, 89354307, 54657879927)
  | 1 => (213231, 25188934, 9500909, 3508394686)
  | _ => (1122975, 228657891, 89354307, 54657879927)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 36) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_348_123_61.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_203_69_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 36 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 36 6 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p36

namespace p37
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 12617⟩
  | _ => ⟨384, 129, 62, 4200000, 12617⟩
private def bonds : List AQInterval := [⟨0, 358, 4, 4839574, 6084920, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 1 book 3101 3349 6084920 (384, 129, 62, 4200000) 37 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 37 6 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p37

namespace p38
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 226, 2, 4970645, 6084920, 60783606106, 60619689173, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 1 book 3101 3349 6084920 (384, 129, 62, 4200000) 38 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 38 6 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p38

namespace p39
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 229, 2, 5101716, 6084920, 51170803193, 51006922387, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 1 book 3101 3349 6084920 (384, 129, 62, 4200000) 39 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 39 6 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p39

namespace p40
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 232, 2, 5232787, 6084920, 41532400286, 41368561165, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 1 book 3101 3349 6084920 (384, 129, 62, 4200000) 40 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 40 6 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p40

namespace p41
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 234, 2, 5363858, 6084920, 45842794494, 45676121190, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 1 book 3101 3349 6084920 (384, 129, 62, 4200000) 41 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 41 6 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p41

namespace p42
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 239, 2, 5494929, 5728942, 40572385870, 40402942697, 0⟩, ⟨0, 237, 2, 5728943, 6084920, 19791597386, 19629304183, 0⟩]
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
  | 0, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_197_69_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 3101 3349 6084920 (384, 129, 62, 4200000) 42 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 42 6 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p42

namespace p43
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 241, 2, 5626000, 6084920, 28495585870, 28327640975, 0⟩]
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
  | 0, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_196_69_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 3101 3349 6084920 (384, 129, 62, 4200000) 43 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 43 6 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p43

namespace p44
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 788⟩
  | _ => ⟨239, 75, 34, 3200000, 788⟩
private def bonds : List AQInterval := [⟨0, 244, 2, 5757071, 6084920, 18620383015, 18452529827, 0⟩]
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
  | 0, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_195_69_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 3101 3349 6084920 (384, 129, 62, 4200000) 44 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 44 6 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p44

theorem choose (d : Nat) (hd : 6 - 1 ≤ d) (hdHi : d ≤ 44)
    (hLive : lamStartExact d 6 3101 3349 ≤ 6084920) (hReg : Regular d 6 1) : HasBook d 6 1 := by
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

end Koala7000.Anchor25QCert.LateHighRegular7040

end BundlePiece2

section BundlePiece3

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.LateHighRegular7040

namespace R6H2

namespace p4
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 208299⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 255, 7, 514231, 1328609, 17362804077, 15773568166, 0⟩, ⟨1, 197, 4, 1328610, 2334775, 63066933434, 62586401145, 0⟩, ⟨2, 228, 3, 2334776, 6084920, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 4 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 4 6 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p4

namespace p5
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 208625⟩
  | 1 => ⟨239, 75, 34, 3200000, 208820⟩
  | 2 => ⟨269, 73, 36, 3200000, 2342⟩
  | _ => ⟨239, 75, 34, 3200000, 208625⟩
private def bonds : List AQInterval := [⟨2, 214, 5, 645302, 1053381, 36494358495, 35838153225, 0⟩, ⟨0, 200, 5, 1053382, 1820865, 16101404361, 15704137974, 0⟩, ⟨1, 180, 2, 1820866, 6084920, 230620441320, 230449433967, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | 2 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_67_34, Koala7000.Anchor25QCert.RegularTail7040.tailRank_67_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_67_34.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (251427, 33621830, 11232782, 5364756628)
  | 1 => (251427, 33621830, 11232782, 5364756628)
  | 2 => (275485, 40860435, 12023165, 7318049585)
  | _ => (251427, 33621830, 11232782, 5364756628)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 5) (b.w - 6) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_234_69_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_234_69_32.symm
  | 2, _ => groupStats_264_67_34.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 5 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 5 6 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p5

namespace p6
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 208354⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 200, 5, 776373, 930551, 40520111625, 39924199539, 0⟩, ⟨0, 199, 5, 930552, 1624354, 15301411635, 14907132276, 0⟩, ⟨0, 205, 4, 1624355, 2695229, 22853239690, 22377696412, 0⟩, ⟨1, 231, 3, 2695230, 6084920, 0, 0, 0⟩]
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
  | 0 => (250173, 33328394, 11175439, 5296092604)
  | 1 => (250173, 33328394, 11175439, 5296092604)
  | _ => (250173, 33328394, 11175439, 5296092604)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 6) (b.w - 6) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_233_69_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_233_69_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 6 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 6 6 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p6

namespace p7
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 139277⟩
  | 2 => ⟨239, 75, 34, 3200000, 208530⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 202, 5, 907444, 1679276, 11805439176, 11213089504, 0⟩, ⟨1, 210, 5, 1679277, 2687770, 0, 0, 0⟩, ⟨2, 221, 3, 2687771, 6084920, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 7 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 7 6 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p7

namespace p8
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 208371⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 265, 6, 1038515, 1864906, 65537615019, 64169128398, 0⟩, ⟨1, 211, 4, 1864907, 2931822, 0, 0, 0⟩, ⟨2, 234, 3, 2931823, 6084920, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 8 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 8 6 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p8

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 208648⟩
  | 2 => ⟨239, 75, 34, 3200000, 139028⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 270, 6, 1169586, 2000790, 22220278830, 20857166265, 0⟩, ⟨1, 214, 4, 2000791, 3099829, 0, 0, 0⟩, ⟨2, 236, 3, 3099830, 6084920, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 9 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 9 6 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 208817⟩
  | 2 => ⟨274, 79, 36, 3200000, 2353⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨2, 243, 5, 1300657, 1728438, 7774083030, 7012081230, 0⟩, ⟨0, 211, 4, 1728439, 2611115, 40015200579, 39692865957, 0⟩, ⟨1, 189, 2, 2611116, 6084920, 185097238380, 184930711569, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_79_36, Koala7000.Anchor25QCert.RegularTail7040.tailRank_79_36)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_79_36.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (383394, 59872956, 19610370, 11174625374)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_274_79_36.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | 2 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_73_34, Koala7000.Anchor25QCert.RegularTail7040.tailRank_73_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_73_34.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (245157, 32167190, 10946067, 5027267608)
  | 1 => (245157, 32167190, 10946067, 5027267608)
  | 2 => (319900, 47900300, 15153810, 8601770800)
  | _ => (245157, 32167190, 10946067, 5027267608)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 6) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_229_69_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_229_69_32.symm
  | 2, _ => groupStats_264_73_34.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 10 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 6 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1428⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1428⟩
private def bonds : List AQInterval := [⟨0, 276, 6, 1431728, 2100752, 29353361262, 27769138252, 0⟩, ⟨1, 218, 4, 2100753, 3082649, 0, 0, 0⟩, ⟨1, 209, 2, 3082650, 6084920, 0, 0, 0⟩]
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
  | 0, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_294_94_45.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_228_69_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 11 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 6 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 208648⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 257, 5, 1562799, 2429154, 31766772860, 30792215431, 0⟩, ⟨1, 212, 3, 2429155, 3801729, 92665006975, 92418079724, 0⟩, ⟨2, 233, 3, 3801730, 6084920, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 12 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 6 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 5852⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 208679⟩
  | _ => ⟨360, 122, 59, 4100000, 5852⟩
private def bonds : List AQInterval := [⟨0, 335, 7, 1693870, 2557427, 39351936000, 36146716800, 0⟩, ⟨1, 215, 3, 2557428, 3965510, 76613806975, 76368871076, 0⟩, ⟨2, 234, 3, 3965511, 6084920, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 13 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 6 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 5877⟩
  | 1 => ⟨239, 75, 34, 3200000, 208792⟩
  | 2 => ⟨239, 75, 34, 3200000, 61984⟩
  | _ => ⟨384, 129, 62, 4200000, 5877⟩
private def bonds : List AQInterval := [⟨0, 353, 7, 1824941, 2585154, 146434944512, 143858273577, 0⟩, ⟨1, 219, 4, 2585155, 3810614, 0, 0, 0⟩, ⟨2, 244, 3, 3810615, 6084920, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 14 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 6 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 18623⟩
  | 1 => ⟨239, 75, 34, 3200000, 62076⟩
  | 2 => ⟨239, 75, 34, 3200000, 208515⟩
  | _ => ⟨384, 129, 62, 4200000, 18623⟩
private def bonds : List AQInterval := [⟨0, 356, 7, 1956012, 2786462, 100445988846, 96620865262, 0⟩, ⟨1, 225, 4, 2786463, 4070437, 0, 0, 0⟩, ⟨2, 245, 3, 4070438, 6084920, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 15 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 6 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 208511⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 284, 5, 2087083, 2896655, 15072069006, 13936569243, 0⟩, ⟨1, 220, 3, 2896656, 4178934, 42457011349, 42218049506, 0⟩, ⟨2, 247, 3, 4178935, 6084920, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 16 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 16 6 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 8544⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 208535⟩
  | _ => ⟨360, 122, 59, 4100000, 8544⟩
private def bonds : List AQInterval := [⟨0, 335, 6, 2218154, 3040017, 131494707891, 129658907637, 0⟩, ⟨1, 227, 3, 3040018, 4376974, 56943380955, 56690555475, 0⟩, ⟨2, 249, 3, 4376975, 6084920, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 17 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 6 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 41298⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 208580⟩
  | _ => ⟨360, 122, 59, 4100000, 41298⟩
private def bonds : List AQInterval := [⟨0, 340, 6, 2349225, 3205067, 26255930400, 24439256415, 0⟩, ⟨1, 223, 3, 3205068, 4589059, 14232717076, 13876420294, 0⟩, ⟨2, 250, 3, 4589060, 6084920, 0, 0, 0⟩]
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
  | 0 => (991800, 197350510, 74506655, 46269072250)
  | 1 => (235125, 29904974, 10487323, 4517085232)
  | 2 => (235125, 29904974, 10487323, 4517085232)
  | _ => (991800, 197350510, 74506655, 46269072250)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_342_116_57.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_221_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_221_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 18 6 2 bonds = true :=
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
private def bonds : List AQInterval := [⟨0, 358, 6, 2480296, 2813062, 245807929419, 243612873543, 0⟩, ⟨1, 218, 3, 2813063, 3831366, 60367406975, 60124486645, 0⟩, ⟨1, 208, 2, 3831367, 6084920, 83805374571, 83558623443, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 19 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 19 6 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 208804⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | 3 => ⟨384, 129, 62, 4200000, 92232⟩
  | _ => ⟨384, 129, 62, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 363, 6, 2611367, 2661553, 124474154592, 122300561330, 0⟩, ⟨3, 365, 6, 2661554, 3488242, 137557104293, 135362305673, 0⟩, ⟨1, 219, 3, 3488243, 5239545, 0, 0, 0⟩, ⟨2, 261, 3, 5239546, 6084920, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_129_62, Koala7000.Anchor25QCert.HighRoute7040.tailRank_129_62)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_129_62.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1373022, 306366690, 114703302, 80603311488)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (1373022, 306366690, 114703302, 80603311488)
  | _ => (1373022, 306366690, 114703302, 80603311488)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.HighRoute7040.groupStats_384_129_62.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_123_60, tailRank_123_60)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | 3 => (baseRank_123_60, tailRank_123_60)
  | _ => (baseRank_123_60, tailRank_123_60)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => rank_eq_123_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | 3, _ => rank_eq_123_60.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1184864, 250808576, 94394206, 62569831584)
  | 1 => (232617, 29351960, 10372637, 4395145018)
  | 2 => (232617, 29351960, 10372637, 4395145018)
  | 3 => (1184864, 250808576, 94394206, 62569831584)
  | _ => (1184864, 250808576, 94394206, 62569831584)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_364_123_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_219_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_219_69_32.symm
  | 3, _ => groupStats_364_123_60.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 3101 3349 6084920 (384, 129, 62, 4200000) 20 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 6 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 208787⟩
  | 2 => ⟨239, 75, 34, 3200000, 62037⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 270, 4, 2742438, 3670215, 17550668757, 17018681214, 0⟩, ⟨1, 223, 3, 3670216, 5484008, 0, 0, 0⟩, ⟨2, 262, 3, 5484009, 6084920, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 21 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 6 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 12577⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 92926⟩
  | _ => ⟨360, 122, 59, 4100000, 12577⟩
private def bonds : List AQInterval := [⟨0, 339, 5, 2873509, 3829990, 193229239039, 191717426912, 0⟩, ⟨1, 209, 2, 3829991, 5684748, 116623620744, 116458587447, 0⟩, ⟨2, 262, 3, 5684749, 6084920, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 22 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 6 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 61724⟩
  | 1 => ⟨239, 75, 34, 3200000, 208613⟩
  | 2 => ⟨239, 75, 34, 3200000, 208774⟩
  | _ => ⟨360, 122, 59, 4100000, 61724⟩
private def bonds : List AQInterval := [⟨0, 342, 5, 3004580, 3802444, 211014982599, 209479041606, 0⟩, ⟨1, 235, 3, 3802445, 5417460, 0, 0, 0⟩, ⟨2, 253, 3, 5417461, 6084920, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 23 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 6 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 18633⟩
  | 1 => ⟨239, 75, 34, 3200000, 139162⟩
  | 2 => ⟨239, 75, 34, 3200000, 208883⟩
  | _ => ⟨384, 129, 62, 4200000, 18633⟩
private def bonds : List AQInterval := [⟨0, 361, 5, 3135651, 4072450, 333971114749, 332158901456, 0⟩, ⟨1, 241, 3, 4072451, 5841631, 0, 0, 0⟩, ⟨2, 254, 3, 5841632, 6084920, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 24 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 6 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 41301⟩
  | 1 => ⟨239, 75, 34, 3200000, 12501⟩
  | 2 => ⟨239, 75, 34, 3200000, 208913⟩
  | _ => ⟨384, 129, 62, 4200000, 41301⟩
private def bonds : List AQInterval := [⟨0, 360, 5, 3266722, 4211034, 186778041804, 185030182608, 0⟩, ⟨1, 244, 3, 4211035, 6001437, 0, 0, 0⟩, ⟨2, 255, 3, 6001438, 6084920, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 25 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 6 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p25

namespace p26
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 61699⟩
  | 1 => ⟨239, 75, 34, 3200000, 208797⟩
  | 2 => ⟨239, 75, 34, 3200000, 209091⟩
  | _ => ⟨384, 129, 62, 4200000, 61699⟩
private def bonds : List AQInterval := [⟨0, 363, 5, 3397793, 4179530, 209940978149, 208165658463, 0⟩, ⟨1, 231, 3, 4179531, 5882220, 0, 0, 0⟩, ⟨2, 243, 3, 5882221, 6084920, 0, 0, 0⟩]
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
  | 0 => (1161440, 242340800, 92477830, 59508662240)
  | 1 => (225093, 27723014, 10028579, 4042456264)
  | 2 => (225093, 27723014, 10028579, 4042456264)
  | _ => (1161440, 242340800, 92477830, 59508662240)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 26) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_358_123_60.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_213_69_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_213_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 26 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 26 6 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p26

namespace p27
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 5729⟩
  | 1 => ⟨239, 75, 34, 3200000, 62100⟩
  | _ => ⟨239, 75, 34, 3200000, 5729⟩
private def bonds : List AQInterval := [⟨0, 233, 3, 3528864, 4696523, 952993911, 712258272, 0⟩, ⟨1, 237, 3, 4696524, 6084920, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 27 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 27 6 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p27

namespace p28
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 92296⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 92296⟩
private def bonds : List AQInterval := [⟨0, 370, 5, 3659935, 4705367, 0, 0, 0⟩, ⟨1, 228, 2, 4705368, 6084920, 80508394494, 80337420489, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 28 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 28 6 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p28

namespace p29
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 92301⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 92301⟩
private def bonds : List AQInterval := [⟨0, 373, 5, 3791006, 4268632, 0, 0, 0⟩, ⟨1, 214, 2, 4268633, 5934855, 95161217809, 94997681996, 0⟩, ⟨1, 246, 2, 5934856, 6084920, 7817183015, 7650670099, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 29 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 29 6 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p29

namespace p30
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 1500⟩
  | 1 => ⟨384, 129, 62, 4200000, 92385⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 376, 5, 3922077, 4049495, 0, 0, 0⟩, ⟨1, 347, 4, 4049496, 5191756, 333657292762, 332312780405, 0⟩, ⟨2, 232, 2, 5191757, 6084920, 56431594494, 56263607517, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 3 book 3101 3349 6084920 (384, 129, 62, 4200000) 30 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 30 6 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p30

namespace p31
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 208867⟩
  | 1 => ⟨217, 80, 36, 3200000, 2297⟩
  | _ => ⟨239, 75, 34, 3200000, 208867⟩
private def bonds : List AQInterval := [⟨1, 194, 2, 4053148, 4920492, 71695635635, 71542087945, 0⟩, ⟨0, 212, 2, 4920493, 6084920, 20706847200, 20564216613, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 1 => (baseRank_80_36, tailRank_80_36)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 1, _ => rank_eq_80_36.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (296370, 37848225, 15217212, 5657636145)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 1, _ => groupStats_217_80_36.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_74_34, Koala7000.Anchor25QCert.RegularTail7040.tailRank_74_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_74_34.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (218823, 26400044, 9741864, 3763297054)
  | 1 => (215250, 23826740, 10205230, 3066942270)
  | _ => (218823, 26400044, 9741864, 3763297054)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 31) (b.w - 6) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_208_69_32.symm
  | 1, _ => groupStats_186_74_34.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 31 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 31 6 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | 1 => ⟨239, 75, 34, 3200000, 208953⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 200, 2, 4184219, 5443283, 46348490778, 46219979496, 0⟩, ⟨1, 213, 2, 5443284, 6084920, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 32 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 32 6 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p32

namespace p33
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 61749⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 61749⟩
private def bonds : List AQInterval := [⟨0, 355, 4, 4315290, 5336844, 169580092762, 168251089607, 0⟩, ⟨1, 234, 2, 5336845, 6084920, 44133994494, 43967533188, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 33 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 33 6 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p33

namespace p34
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 61760⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 61760⟩
private def bonds : List AQInterval := [⟨0, 356, 4, 4446361, 5704451, 179286275637, 177949556390, 0⟩, ⟨1, 241, 2, 5704452, 6084920, 28188385870, 28020479087, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 34 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 34 6 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p34

namespace p35
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 92375⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 92375⟩
private def bonds : List AQInterval := [⟨0, 360, 4, 4577432, 5929495, 97302275637, 95973305830, 0⟩, ⟨1, 242, 2, 5929496, 6084920, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 35 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 35 6 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p35

namespace p36
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 138306⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 129, 62, 4200000, 138306⟩
private def bonds : List AQInterval := [⟨0, 363, 4, 4708503, 6084920, 5460892762, 4147402779, 0⟩]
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
  | 0 => (1122400, 228540160, 89283870, 54629813920)
  | 1 => (212553, 25108424, 9455149, 3497210794)
  | _ => (1122400, 228540160, 89283870, 54629813920)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 36) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_348_123_60.symm
  | 1, _ => groupStats_203_69_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 36 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 36 6 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p36

namespace p37
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 27746⟩
  | _ => ⟨384, 129, 62, 4200000, 27746⟩
private def bonds : List AQInterval := [⟨0, 359, 4, 4839574, 6084920, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 1 book 3101 3349 6084920 (384, 129, 62, 4200000) 37 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 37 6 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p37

namespace p38
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 227, 2, 4970645, 6084920, 59004403193, 58839550531, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 1 book 3101 3349 6084920 (384, 129, 62, 4200000) 38 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 38 6 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p38

namespace p39
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 230, 2, 5101716, 6084920, 49366000286, 49201189309, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 1 book 3101 3349 6084920 (384, 129, 62, 4200000) 39 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 39 6 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p39

namespace p40
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 232, 2, 5232787, 6084920, 37327600286, 37164282823, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 1 book 3101 3349 6084920 (384, 129, 62, 4200000) 40 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 40 6 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p40

namespace p41
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 237, 2, 5363858, 6084920, 48252385870, 48081989897, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 1 book 3101 3349 6084920 (384, 129, 62, 4200000) 41 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 41 6 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p41

namespace p42
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 62077⟩
  | 1 => ⟨239, 75, 34, 3200000, 208963⟩
  | _ => ⟨239, 75, 34, 3200000, 62077⟩
private def bonds : List AQInterval := [⟨0, 224, 2, 5494929, 5940730, 262029560, 114932326, 0⟩, ⟨1, 218, 2, 5940731, 6084920, 0, 0, 0⟩]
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
  | 0, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_197_69_32.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_197_69_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6084920 (384, 129, 62, 4200000) 42 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 42 6 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p42

namespace p43
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 242, 2, 5626000, 6084920, 26338783015, 26169972263, 0⟩]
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
  | 0, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_196_69_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 3101 3349 6084920 (384, 129, 62, 4200000) 43 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 43 6 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p43

namespace p44
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 243, 2, 5757071, 6084920, 12137185870, 11971270439, 0⟩]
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
  | 0, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_195_69_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 3101 3349 6084920 (384, 129, 62, 4200000) 44 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 44 6 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p44

theorem choose (d : Nat) (hd : 6 - 2 ≤ d) (hdHi : d ≤ 44)
    (hLive : lamStartExact d 6 3101 3349 ≤ 6084920) (hReg : Regular d 6 2) : HasBook d 6 2 := by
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

end Koala7000.Anchor25QCert.LateHighRegular7040

end BundlePiece3
