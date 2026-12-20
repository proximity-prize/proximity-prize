import ProximityPrize.SubmissionLower.AnchorCover7024
import ProximityPrize.SubmissionLower.MiddleRegularCache7045Bundle000
import ProximityPrize.SubmissionLower.MiddleRegularCache7045Bundle001
import ProximityPrize.SubmissionLower.MiddleRegularCache7045Bundle002
import ProximityPrize.SubmissionLower.Packed7045Independent_317c0e185d455fb3_0Bundle000

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.Regular7045R9H4

namespace p5
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2350000, 36996⟩
  | 1 => ⟨300, 93, 43, 2350000, 22474⟩
  | 2 => ⟨305, 100, 47, 2350000, 23091⟩
  | 3 => ⟨284, 88, 43, 2350000, 26316⟩
  | 4 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨284, 88, 43, 2350000, 36996⟩
private def bonds : List AQInterval := [⟨0, 218, 4, 639746, 1412516, 48609186020, 47644965262, 0⟩, ⟨1, 244, 4, 1412517, 1856388, 23897992170, 23155690170, 0⟩, ⟨2, 256, 4, 1856389, 2212613, 7877844723, 7042324653, 0⟩, ⟨3, 236, 3, 2212614, 2729009, 54448558850, 53977006370, 0⟩, ⟨4, 245, 2, 2729010, 6000000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_88_43)
  | 1 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_93_43)
  | 2 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.RegularCache7045.tailRank_100_47)
  | 3 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_88_43)
  | 4 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_88_43)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_93_43.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_100_47.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_88_43.symm
  | 4, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_88_43.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (571098, 98518706, 34375264, 20185283404)
  | 2 => (663552, 117216936, 42927440, 24474067704)
  | 3 => (487784, 79655026, 27846962, 15450598174)
  | 4 => (487784, 79655026, 27846962, 15450598174)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_284_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_300_93_43.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_305_100_47.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_284_88_43.symm
  | 4, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_284_88_43.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_79_39)
  | 1 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_84_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_84_39)
  | 2 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_91_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_91_43)
  | 3 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_79_39)
  | 4 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_79_39)
  | _ => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_79_39)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_79_39.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_84_39.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_91_43.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_79_39.symm
  | 4, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_79_39.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (394420, 62587320, 20258920, 11886315740)
  | 1 => (467360, 78465420, 25465520, 15758412740)
  | 2 => (550858, 94771292, 32503086, 19400598910)
  | 3 => (394420, 62587320, 20258920, 11886315740)
  | 4 => (394420, 62587320, 20258920, 11886315740)
  | _ => (394420, 62587320, 20258920, 11886315740)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 5) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_279_79_39.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_295_84_39.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_300_91_43.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_279_79_39.symm
  | 4, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_279_79_39.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 122 2600 6000000 (383, 122, 58, 2350000) 5 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : RegularBook7045 5 9 4 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p5

namespace p6
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2350000, 36601⟩
  | 1 => ⟨300, 93, 43, 2350000, 22546⟩
  | 2 => ⟨305, 100, 47, 2350000, 22690⟩
  | 3 => ⟨284, 88, 43, 2350000, 25993⟩
  | 4 => ⟨284, 88, 43, 2350000, 8876⟩
  | _ => ⟨284, 88, 43, 2350000, 36601⟩
private def bonds : List AQInterval := [⟨0, 221, 4, 770817, 1536488, 29333255856, 28373046133, 0⟩, ⟨1, 246, 4, 1536489, 1944426, 1046610046, 183998400, 0⟩, ⟨2, 258, 4, 1944427, 2280272, 10230174164, 9384111254, 0⟩, ⟨3, 237, 3, 2280273, 2761938, 55618852788, 55144092468, 0⟩, ⟨4, 244, 2, 2761939, 6000000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_88_43)
  | 1 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_93_43)
  | 2 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.RegularCache7045.tailRank_100_47)
  | 3 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_88_43)
  | 4 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_88_43)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_93_43.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_100_47.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_88_43.symm
  | 4, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_88_43.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (571098, 98518706, 34375264, 20185283404)
  | 2 => (663552, 117216936, 42927440, 24474067704)
  | 3 => (487784, 79655026, 27846962, 15450598174)
  | 4 => (487784, 79655026, 27846962, 15450598174)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_284_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_300_93_43.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_305_100_47.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_284_88_43.symm
  | 4, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_284_88_43.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_79_39)
  | 1 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_84_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_84_39)
  | 2 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_91_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_91_43)
  | 3 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_79_39)
  | 4 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_79_39)
  | _ => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_79_39)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_79_39.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_84_39.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_91_43.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_79_39.symm
  | 4, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_79_39.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (392780, 62129760, 20172820, 11758656500)
  | 1 => (465520, 77922620, 25363020, 15598286740)
  | 2 => (548702, 94124492, 32372824, 19206558910)
  | 3 => (392780, 62129760, 20172820, 11758656500)
  | 4 => (392780, 62129760, 20172820, 11758656500)
  | _ => (392780, 62129760, 20172820, 11758656500)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 6) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_278_79_39.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_294_84_39.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_299_91_43.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_278_79_39.symm
  | 4, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_278_79_39.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 122 2600 6000000 (383, 122, 58, 2350000) 6 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : RegularBook7045 6 9 4 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p6

namespace p7
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2350000, 37934⟩
  | 1 => ⟨300, 93, 43, 2350000, 22795⟩
  | 2 => ⟨305, 100, 47, 2350000, 22131⟩
  | 3 => ⟨284, 88, 43, 2350000, 24405⟩
  | 4 => ⟨300, 93, 43, 2350000, 22145⟩
  | 5 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨284, 88, 43, 2350000, 37934⟩
private def bonds : List AQInterval := [⟨0, 223, 4, 901888, 1640659, 10721810797, 9765473838, 0⟩, ⟨1, 248, 4, 1640660, 1992793, 0, 0, 0⟩, ⟨2, 259, 4, 1992794, 2309356, 0, 0, 0⟩, ⟨3, 238, 3, 2309357, 2764903, 56800896731, 56322928571, 0⟩, ⟨4, 246, 2, 2764904, 4179859, 267384591621, 266958105381, 0⟩, ⟨5, 248, 2, 4179860, 6000000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_88_43)
  | 1 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_93_43)
  | 2 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.RegularCache7045.tailRank_100_47)
  | 3 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_88_43)
  | 4 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_93_43)
  | 5 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_88_43)
private theorem hyT : ∀ i, i < 6 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_93_43.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_100_47.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_88_43.symm
  | 4, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_93_43.symm
  | 5, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_88_43.symm
  | k + 6, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (571098, 98518706, 34375264, 20185283404)
  | 2 => (663552, 117216936, 42927440, 24474067704)
  | 3 => (487784, 79655026, 27846962, 15450598174)
  | 4 => (571098, 98518706, 34375264, 20185283404)
  | 5 => (487784, 79655026, 27846962, 15450598174)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 6 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_284_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_300_93_43.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_305_100_47.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_284_88_43.symm
  | 4, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_300_93_43.symm
  | 5, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_284_88_43.symm
  | k + 6, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_79_39)
  | 1 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_84_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_84_39)
  | 2 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_91_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_91_43)
  | 3 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_79_39)
  | 4 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_84_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_84_39)
  | 5 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_79_39)
  | _ => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_79_39)
private theorem hpT : ∀ i, decide (i < 6) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_79_39.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_84_39.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_91_43.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_79_39.symm
  | 4, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_84_39.symm
  | 5, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_79_39.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (391140, 61673840, 20086720, 11631910740)
  | 1 => (463680, 77381660, 25260520, 15439244500)
  | 2 => (546546, 93479848, 32242562, 19013810354)
  | 3 => (391140, 61673840, 20086720, 11631910740)
  | 4 => (463680, 77381660, 25260520, 15439244500)
  | 5 => (391140, 61673840, 20086720, 11631910740)
  | _ => (391140, 61673840, 20086720, 11631910740)
private theorem hpS : ∀ i, decide (i < 6) = true → pS i = let b := book i; statsWU (b.D - 7) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_277_79_39.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_293_84_39.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_298_91_43.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_277_79_39.symm
  | 4, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_293_84_39.symm
  | 5, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_277_79_39.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 6 book 122 2600 6000000 (383, 122, 58, 2350000) 7 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 6)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : RegularBook7045 7 9 4 :=
  ⟨6, book, bonds, by decide +kernel, tested⟩
end p7

namespace p8
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 2350000, 32222⟩
  | 1 => ⟨305, 100, 47, 2350000, 20511⟩
  | 2 => ⟨305, 100, 47, 2350000, 21257⟩
  | 3 => ⟨284, 88, 43, 2350000, 25174⟩
  | 4 => ⟨300, 93, 43, 2350000, 26439⟩
  | 5 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨300, 93, 43, 2350000, 32222⟩
private def bonds : List AQInterval := [⟨0, 239, 4, 1032959, 1759125, 53610871278, 52482647491, 0⟩, ⟨1, 254, 4, 1759126, 2069293, 35553774164, 34253834203, 0⟩, ⟨2, 261, 4, 2069294, 2365573, 0, 0, 0⟩, ⟨3, 238, 3, 2365574, 2819089, 37871664916, 37406528116, 0⟩, ⟨4, 259, 3, 2819090, 3366676, 55595179178, 55035528458, 0⟩, ⟨5, 249, 2, 3366677, 6000000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_93_43)
  | 1 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.RegularCache7045.tailRank_100_47)
  | 2 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.RegularCache7045.tailRank_100_47)
  | 3 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_88_43)
  | 4 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_93_43)
  | 5 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_93_43)
private theorem hyT : ∀ i, i < 6 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_100_47.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_100_47.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_88_43.symm
  | 4, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_93_43.symm
  | 5, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_88_43.symm
  | k + 6, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (663552, 117216936, 42927440, 24474067704)
  | 2 => (663552, 117216936, 42927440, 24474067704)
  | 3 => (487784, 79655026, 27846962, 15450598174)
  | 4 => (571098, 98518706, 34375264, 20185283404)
  | 5 => (487784, 79655026, 27846962, 15450598174)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 6 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_300_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_305_100_47.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_305_100_47.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_284_88_43.symm
  | 4, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_300_93_43.symm
  | 5, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_284_88_43.symm
  | k + 6, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_84_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_84_39)
  | 1 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_91_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_91_43)
  | 2 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_91_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_91_43)
  | 3 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_79_39)
  | 4 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_84_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_84_39)
  | 5 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_79_39)
  | _ => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_84_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_84_39)
private theorem hpT : ∀ i, decide (i < 6) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_84_39.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_91_43.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_91_43.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_79_39.symm
  | 4, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_84_39.symm
  | 5, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_79_39.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (461840, 76842540, 25158020, 15281282340)
  | 1 => (544390, 92837360, 32112300, 18822348930)
  | 2 => (544390, 92837360, 32112300, 18822348930)
  | 3 => (389500, 61219560, 20000620, 11506075180)
  | 4 => (461840, 76842540, 25158020, 15281282340)
  | 5 => (389500, 61219560, 20000620, 11506075180)
  | _ => (461840, 76842540, 25158020, 15281282340)
private theorem hpS : ∀ i, decide (i < 6) = true → pS i = let b := book i; statsWU (b.D - 8) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_292_84_39.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_297_91_43.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_297_91_43.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_276_79_39.symm
  | 4, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_292_84_39.symm
  | 5, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_276_79_39.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 6 book 122 2600 6000000 (383, 122, 58, 2350000) 8 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 6)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : RegularBook7045 8 9 4 :=
  ⟨6, book, bonds, by decide +kernel, tested⟩
end p8

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 2350000, 35739⟩
  | 1 => ⟨305, 100, 47, 2350000, 20151⟩
  | 2 => ⟨284, 88, 43, 2350000, 22770⟩
  | 3 => ⟨284, 88, 43, 2350000, 23737⟩
  | 4 => ⟨305, 100, 47, 2350000, 26082⟩
  | 5 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨300, 93, 43, 2350000, 35739⟩
private def bonds : List AQInterval := [⟨0, 241, 4, 1164030, 1890318, 35894068837, 34769531653, 0⟩, ⟨1, 257, 4, 1890319, 2190779, 9034034436, 8034805766, 0⟩, ⟨2, 235, 3, 2190780, 2533531, 53287664916, 52819320276, 0⟩, ⟨3, 242, 3, 2533532, 3035038, 23616558850, 23151422050, 0⟩, ⟨4, 267, 3, 3035039, 3603167, 92661544087, 92003670871, 0⟩, ⟨5, 251, 2, 3603168, 6000000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_93_43)
  | 1 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.RegularCache7045.tailRank_100_47)
  | 2 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_88_43)
  | 3 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_88_43)
  | 4 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.RegularCache7045.tailRank_100_47)
  | 5 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_93_43)
private theorem hyT : ∀ i, i < 6 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_100_47.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_88_43.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_88_43.symm
  | 4, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_100_47.symm
  | 5, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_88_43.symm
  | k + 6, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (663552, 117216936, 42927440, 24474067704)
  | 2 => (487784, 79655026, 27846962, 15450598174)
  | 3 => (487784, 79655026, 27846962, 15450598174)
  | 4 => (663552, 117216936, 42927440, 24474067704)
  | 5 => (487784, 79655026, 27846962, 15450598174)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 6 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_300_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_305_100_47.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_284_88_43.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_284_88_43.symm
  | 4, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_305_100_47.symm
  | 5, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_284_88_43.symm
  | k + 6, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_84_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_84_39)
  | 1 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_91_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_91_43)
  | 2 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_79_39)
  | 3 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_79_39)
  | 4 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_91_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_91_43)
  | 5 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_79_39)
  | _ => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_84_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_84_39)
private theorem hpT : ∀ i, decide (i < 6) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_84_39.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_91_43.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_79_39.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_79_39.symm
  | 4, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_91_43.symm
  | 5, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_79_39.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (460000, 76305260, 25055520, 15124396580)
  | 1 => (542234, 92197028, 31982038, 18632170326)
  | 2 => (387860, 60766920, 19914520, 11381146540)
  | 3 => (387860, 60766920, 19914520, 11381146540)
  | 4 => (542234, 92197028, 31982038, 18632170326)
  | 5 => (387860, 60766920, 19914520, 11381146540)
  | _ => (460000, 76305260, 25055520, 15124396580)
private theorem hpS : ∀ i, decide (i < 6) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_291_84_39.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_296_91_43.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_275_79_39.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_275_79_39.symm
  | 4, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_296_91_43.symm
  | 5, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_275_79_39.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 6 book 122 2600 6000000 (383, 122, 58, 2350000) 9 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 6)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : RegularBook7045 9 9 4 :=
  ⟨6, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 2350000, 35691⟩
  | 1 => ⟨305, 100, 47, 2350000, 21178⟩
  | 2 => ⟨284, 88, 43, 2350000, 22040⟩
  | 3 => ⟨284, 88, 43, 2350000, 24431⟩
  | 4 => ⟨305, 100, 47, 2350000, 26428⟩
  | 5 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨300, 93, 43, 2350000, 35691⟩
private def bonds : List AQInterval := [⟨0, 244, 4, 1295101, 1996572, 15054308828, 13934108087, 0⟩, ⟨1, 259, 4, 1996573, 2290788, 0, 0, 0⟩, ⟨2, 237, 3, 2290789, 2676942, 55618852788, 55144092468, 0⟩, ⟨3, 244, 3, 2676943, 3167852, 25968896731, 25497344251, 0⟩, ⟨4, 269, 3, 3167853, 3720887, 70188501772, 69539062828, 0⟩, ⟨5, 252, 2, 3720888, 6000000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_93_43)
  | 1 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.RegularCache7045.tailRank_100_47)
  | 2 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_88_43)
  | 3 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_88_43)
  | 4 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.RegularCache7045.tailRank_100_47)
  | 5 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_93_43)
private theorem hyT : ∀ i, i < 6 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_100_47.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_88_43.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_88_43.symm
  | 4, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_100_47.symm
  | 5, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_88_43.symm
  | k + 6, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (663552, 117216936, 42927440, 24474067704)
  | 2 => (487784, 79655026, 27846962, 15450598174)
  | 3 => (487784, 79655026, 27846962, 15450598174)
  | 4 => (663552, 117216936, 42927440, 24474067704)
  | 5 => (487784, 79655026, 27846962, 15450598174)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 6 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_300_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_305_100_47.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_284_88_43.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_284_88_43.symm
  | 4, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_305_100_47.symm
  | 5, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_284_88_43.symm
  | k + 6, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_84_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_84_39)
  | 1 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_91_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_91_43)
  | 2 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_79_39)
  | 3 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_79_39)
  | 4 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_91_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_91_43)
  | 5 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_79_39)
  | _ => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_84_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_84_39)
private theorem hpT : ∀ i, decide (i < 6) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_84_39.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_91_43.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_79_39.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_79_39.symm
  | 4, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_91_43.symm
  | 5, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_79_39.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (458160, 75769820, 24953020, 14968583540)
  | 1 => (540078, 91558852, 31851776, 18443270230)
  | 2 => (386220, 60315920, 19828420, 11257121540)
  | 3 => (386220, 60315920, 19828420, 11257121540)
  | 4 => (540078, 91558852, 31851776, 18443270230)
  | 5 => (386220, 60315920, 19828420, 11257121540)
  | _ => (458160, 75769820, 24953020, 14968583540)
private theorem hpS : ∀ i, decide (i < 6) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_290_84_39.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_295_91_43.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_274_79_39.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_274_79_39.symm
  | 4, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_295_91_43.symm
  | 5, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_274_79_39.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 6 book 122 2600 6000000 (383, 122, 58, 2350000) 10 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 6)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : RegularBook7045 10 9 4 :=
  ⟨6, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 2350000, 29503⟩
  | 1 => ⟨305, 100, 47, 2350000, 22352⟩
  | 2 => ⟨284, 88, 43, 2350000, 21796⟩
  | 3 => ⟨284, 88, 43, 2350000, 22821⟩
  | 4 => ⟨300, 93, 43, 2350000, 26999⟩
  | 5 => ⟨284, 88, 43, 2350000, 19694⟩
  | _ => ⟨300, 93, 43, 2350000, 29503⟩
private def bonds : List AQInterval := [⟨0, 248, 4, 1426172, 2014978, 0, 0, 0⟩, ⟨1, 259, 4, 2014979, 2316118, 0, 0, 0⟩, ⟨2, 237, 3, 2316119, 2705358, 55618852788, 55144092468, 0⟩, ⟨3, 245, 3, 2705359, 3203034, 8200558850, 7738629890, 0⟩, ⟨4, 265, 3, 3203035, 3718671, 21003179178, 20450726538, 0⟩, ⟨5, 249, 2, 3718672, 6000000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_93_43)
  | 1 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.RegularCache7045.tailRank_100_47)
  | 2 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_88_43)
  | 3 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_88_43)
  | 4 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_93_43)
  | 5 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_93_43)
private theorem hyT : ∀ i, i < 6 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_100_47.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_88_43.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_88_43.symm
  | 4, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_93_43.symm
  | 5, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_88_43.symm
  | k + 6, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (663552, 117216936, 42927440, 24474067704)
  | 2 => (487784, 79655026, 27846962, 15450598174)
  | 3 => (487784, 79655026, 27846962, 15450598174)
  | 4 => (571098, 98518706, 34375264, 20185283404)
  | 5 => (487784, 79655026, 27846962, 15450598174)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 6 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_300_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_305_100_47.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_284_88_43.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_284_88_43.symm
  | 4, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_300_93_43.symm
  | 5, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_284_88_43.symm
  | k + 6, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_84_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_84_39)
  | 1 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_91_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_91_43)
  | 2 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_79_39)
  | 3 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_79_39)
  | 4 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_84_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_84_39)
  | 5 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_79_39)
  | _ => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_84_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_84_39)
private theorem hpT : ∀ i, decide (i < 6) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_84_39.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_91_43.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_79_39.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_79_39.symm
  | 4, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_84_39.symm
  | 5, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_79_39.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (456320, 75236220, 24850520, 14813839540)
  | 1 => (537922, 90922832, 31721514, 18255644330)
  | 2 => (384580, 59866560, 19742320, 11133996900)
  | 3 => (384580, 59866560, 19742320, 11133996900)
  | 4 => (456320, 75236220, 24850520, 14813839540)
  | 5 => (384580, 59866560, 19742320, 11133996900)
  | _ => (456320, 75236220, 24850520, 14813839540)
private theorem hpS : ∀ i, decide (i < 6) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_289_84_39.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_294_91_43.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_273_79_39.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_273_79_39.symm
  | 4, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_289_84_39.symm
  | 5, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_273_79_39.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 6 book 122 2600 6000000 (383, 122, 58, 2350000) 11 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 6)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : RegularBook7045 11 9 4 :=
  ⟨6, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 2350000, 16717⟩
  | 1 => ⟨305, 100, 47, 2350000, 22482⟩
  | 2 => ⟨284, 88, 43, 2350000, 21419⟩
  | 3 => ⟨284, 88, 43, 2350000, 21950⟩
  | 4 => ⟨300, 93, 43, 2350000, 25713⟩
  | 5 => ⟨284, 88, 43, 2350000, 27662⟩
  | _ => ⟨305, 100, 47, 2350000, 16717⟩
private def bonds : List AQInterval := [⟨0, 260, 4, 1557243, 2053819, 56520086630, 55210417378, 0⟩, ⟨1, 260, 4, 2053820, 2337362, 0, 0, 0⟩, ⟨2, 237, 3, 2337363, 2711581, 36717820985, 36255892025, 0⟩, ⟨3, 245, 3, 2711582, 3196575, 8200558850, 7738629890, 0⟩, ⟨4, 265, 3, 3196576, 3713050, 21003179178, 20450726538, 0⟩, ⟨5, 222, 1, 3713051, 6000000, 343066780226, 342839023586, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.RegularCache7045.tailRank_100_47)
  | 1 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.RegularCache7045.tailRank_100_47)
  | 2 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_88_43)
  | 3 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_88_43)
  | 4 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_93_43)
  | 5 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.RegularCache7045.tailRank_100_47)
private theorem hyT : ∀ i, i < 6 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_100_47.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_88_43.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_88_43.symm
  | 4, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_93_43.symm
  | 5, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_88_43.symm
  | k + 6, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (663552, 117216936, 42927440, 24474067704)
  | 2 => (487784, 79655026, 27846962, 15450598174)
  | 3 => (487784, 79655026, 27846962, 15450598174)
  | 4 => (571098, 98518706, 34375264, 20185283404)
  | 5 => (487784, 79655026, 27846962, 15450598174)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 6 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_305_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_305_100_47.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_284_88_43.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_284_88_43.symm
  | 4, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_300_93_43.symm
  | 5, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_284_88_43.symm
  | k + 6, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_91_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_91_43)
  | 1 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_91_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_91_43)
  | 2 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_79_39)
  | 3 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_79_39)
  | 4 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_84_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_84_39)
  | 5 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_79_39)
  | _ => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_91_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_91_43)
private theorem hpT : ∀ i, decide (i < 6) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_91_43.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_91_43.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_79_39.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_79_39.symm
  | 4, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_84_39.symm
  | 5, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_79_39.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (535766, 90288968, 31591252, 18069288314)
  | 1 => (535766, 90288968, 31591252, 18069288314)
  | 2 => (382940, 59418840, 19656220, 11011769340)
  | 3 => (382940, 59418840, 19656220, 11011769340)
  | 4 => (454480, 74704460, 24748020, 14660160900)
  | 5 => (382940, 59418840, 19656220, 11011769340)
  | _ => (535766, 90288968, 31591252, 18069288314)
private theorem hpS : ∀ i, decide (i < 6) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_293_91_43.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_293_91_43.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_272_79_39.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_272_79_39.symm
  | 4, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_288_84_39.symm
  | 5, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_272_79_39.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 6 book 122 2600 6000000 (383, 122, 58, 2350000) 12 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 6)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : RegularBook7045 12 9 4 :=
  ⟨6, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 2350000, 19584⟩
  | 1 => ⟨284, 88, 43, 2350000, 20948⟩
  | 2 => ⟨284, 88, 43, 2350000, 20584⟩
  | 3 => ⟨300, 93, 43, 2350000, 23535⟩
  | 4 => ⟨305, 100, 47, 2350000, 24802⟩
  | 5 => ⟨284, 88, 43, 2350000, 27718⟩
  | _ => ⟨305, 100, 47, 2350000, 19584⟩
private def bonds : List AQInterval := [⟨0, 262, 4, 1688314, 2221540, 31281615721, 29977198219, 0⟩, ⟨1, 234, 3, 2221541, 2477502, 52133820985, 51668684185, 0⟩, ⟨2, 240, 3, 2477503, 2894428, 40202852788, 39490853344, 0⟩, ⟨3, 259, 3, 2894429, 3350799, 33763699328, 33218444768, 0⟩, ⟨4, 272, 3, 3350800, 3871519, 49922101772, 49276879964, 0⟩, ⟨5, 223, 1, 3871520, 6000000, 335358780226, 335132627506, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.RegularCache7045.tailRank_100_47)
  | 1 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_88_43)
  | 2 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_88_43)
  | 3 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_93_43)
  | 4 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.RegularCache7045.tailRank_100_47)
  | 5 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.RegularCache7045.tailRank_100_47)
private theorem hyT : ∀ i, i < 6 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_88_43.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_88_43.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_93_43.symm
  | 4, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_100_47.symm
  | 5, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_88_43.symm
  | k + 6, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | 2 => (487784, 79655026, 27846962, 15450598174)
  | 3 => (571098, 98518706, 34375264, 20185283404)
  | 4 => (663552, 117216936, 42927440, 24474067704)
  | 5 => (487784, 79655026, 27846962, 15450598174)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 6 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_305_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_284_88_43.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_284_88_43.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_300_93_43.symm
  | 4, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_305_100_47.symm
  | 5, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_284_88_43.symm
  | k + 6, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_91_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_91_43)
  | 1 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_79_39)
  | 2 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_79_39)
  | 3 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_84_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_84_39)
  | 4 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_91_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_91_43)
  | 5 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_79_39)
  | _ => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_91_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_91_43)
private theorem hpT : ∀ i, decide (i < 6) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_91_43.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_79_39.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_79_39.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_84_39.symm
  | 4, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_91_43.symm
  | 5, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_79_39.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (533610, 89657260, 31460990, 17884197870)
  | 1 => (381300, 58972760, 19570120, 10890435580)
  | 2 => (381300, 58972760, 19570120, 10890435580)
  | 3 => (452640, 74174540, 24645520, 14507543940)
  | 4 => (533610, 89657260, 31460990, 17884197870)
  | 5 => (381300, 58972760, 19570120, 10890435580)
  | _ => (533610, 89657260, 31460990, 17884197870)
private theorem hpS : ∀ i, decide (i < 6) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_292_91_43.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_271_79_39.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_271_79_39.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_287_84_39.symm
  | 4, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_292_91_43.symm
  | 5, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_271_79_39.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 6 book 122 2600 6000000 (383, 122, 58, 2350000) 13 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 6)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : RegularBook7045 13 9 4 :=
  ⟨6, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 2350000, 22253⟩
  | 1 => ⟨284, 88, 43, 2350000, 19958⟩
  | 2 => ⟨284, 88, 43, 2350000, 20855⟩
  | 3 => ⟨300, 93, 43, 2350000, 23166⟩
  | 4 => ⟨305, 100, 47, 2350000, 25575⟩
  | 5 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨305, 100, 47, 2350000, 22253⟩
private def bonds : List AQInterval := [⟨0, 264, 4, 1819385, 2358353, 7189849602, 5890445237, 0⟩, ⟨1, 237, 3, 2358354, 2698926, 36717820985, 36255892025, 0⟩, ⟨2, 244, 3, 2698927, 3139676, 7039664916, 6580943796, 0⟩, ⟨3, 264, 3, 3139677, 3630911, 19478035889, 18929182289, 0⟩, ⟨4, 277, 3, 3630912, 4187949, 7213209470, 6580639070, 0⟩, ⟨5, 258, 2, 4187950, 6000000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.RegularCache7045.tailRank_100_47)
  | 1 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_88_43)
  | 2 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_88_43)
  | 3 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_93_43)
  | 4 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.RegularCache7045.tailRank_100_47)
  | 5 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.RegularCache7045.tailRank_100_47)
private theorem hyT : ∀ i, i < 6 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_88_43.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_88_43.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_93_43.symm
  | 4, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_100_47.symm
  | 5, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_88_43.symm
  | k + 6, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | 2 => (487784, 79655026, 27846962, 15450598174)
  | 3 => (571098, 98518706, 34375264, 20185283404)
  | 4 => (663552, 117216936, 42927440, 24474067704)
  | 5 => (487784, 79655026, 27846962, 15450598174)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 6 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_305_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_284_88_43.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_284_88_43.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_300_93_43.symm
  | 4, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_305_100_47.symm
  | 5, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_284_88_43.symm
  | k + 6, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_91_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_91_43)
  | 1 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_79_39)
  | 2 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_79_39)
  | 3 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_84_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_84_39)
  | 4 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_91_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_91_43)
  | 5 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_79_39)
  | _ => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_91_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_91_43)
private theorem hpT : ∀ i, decide (i < 6) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_91_43.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_79_39.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_79_39.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_84_39.symm
  | 4, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_91_43.symm
  | 5, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_79_39.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (531454, 89027708, 31330728, 17700368686)
  | 1 => (379660, 58528320, 19484020, 10769992340)
  | 2 => (379660, 58528320, 19484020, 10769992340)
  | 3 => (450800, 73646460, 24543020, 14355984980)
  | 4 => (531454, 89027708, 31330728, 17700368686)
  | 5 => (379660, 58528320, 19484020, 10769992340)
  | _ => (531454, 89027708, 31330728, 17700368686)
private theorem hpS : ∀ i, decide (i < 6) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_291_91_43.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_270_79_39.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_270_79_39.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_286_84_39.symm
  | 4, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_291_91_43.symm
  | 5, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_270_79_39.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 6 book 122 2600 6000000 (383, 122, 58, 2350000) 14 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 6)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : RegularBook7045 14 9 4 :=
  ⟨6, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 2350000, 25998⟩
  | 1 => ⟨217, 63, 28, 2350000, 21444⟩
  | 2 => ⟨217, 68, 31, 2350000, 23474⟩
  | 3 => ⟨217, 80, 36, 2350000, 27038⟩
  | 4 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨274, 79, 36, 2350000, 25998⟩
private def bonds : List AQInterval := [⟨0, 228, 3, 1950456, 2658139, 11215190215, 10650417264, 0⟩, ⟨1, 178, 2, 2658140, 3098748, 11082353616, 10959565716, 0⟩, ⟨2, 184, 2, 3098749, 3661339, 7599619104, 7460679534, 0⟩, ⟨3, 191, 2, 3661340, 4399141, 15486132370, 15303138790, 0⟩, ⟨4, 259, 2, 4399142, 6000000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.RegularCache7045.tailRank_79_36)
  | 1 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_63_28, Koala7000.Anchor25QCert.RegularCache7045.tailRank_63_28)
  | 2 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_68_31, Koala7000.Anchor25QCert.RegularCache7045.tailRank_68_31)
  | 3 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_80_36, Koala7000.Anchor25QCert.RegularCache7045.tailRank_80_36)
  | 4 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.RegularCache7045.tailRank_79_36)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_79_36.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_63_28.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_68_31.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_80_36.symm
  | 4, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_88_43.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | 1 => (194706, 24099348, 7916188, 3564468474)
  | 2 => (223744, 27954928, 9821536, 4146890448)
  | 3 => (296370, 37848225, 15217212, 5657636145)
  | 4 => (487784, 79655026, 27846962, 15450598174)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_274_79_36.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_217_63_28.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_217_68_31.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_217_80_36.symm
  | 4, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_284_88_43.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_70_32, Koala7000.Anchor25QCert.RegularCache7045.tailRank_70_32)
  | 1 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_54_24, Koala7000.Anchor25QCert.RegularCache7045.tailRank_54_24)
  | 2 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_59_27, Koala7000.Anchor25QCert.RegularCache7045.tailRank_59_27)
  | 3 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.RegularCache7045.tailRank_71_32)
  | 4 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_79_39)
  | _ => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_70_32, Koala7000.Anchor25QCert.RegularCache7045.tailRank_70_32)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_70_32.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_54_24.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_59_27.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_71_32.symm
  | 4, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_79_39.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (289575, 42427671, 13142217, 7469396649)
  | 1 => (136400, 15566650, 4759700, 2137609650)
  | 2 => (160314, 18484312, 6115466, 2545856698)
  | 3 => (221100, 26107840, 10088760, 3624428500)
  | 4 => (378020, 58085520, 19397920, 10650436340)
  | _ => (289575, 42427671, 13142217, 7469396649)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_259_70_32.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_202_54_24.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_202_59_27.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_202_71_32.symm
  | 4, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_269_79_39.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 122 2600 6000000 (383, 122, 58, 2350000) 15 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : RegularBook7045 15 9 4 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 2350000, 27365⟩
  | 1 => ⟨284, 88, 43, 2350000, 20786⟩
  | 2 => ⟨217, 68, 31, 2350000, 23724⟩
  | 3 => ⟨217, 80, 36, 2350000, 26922⟩
  | 4 => ⟨284, 88, 43, 2350000, 26127⟩
  | _ => ⟨274, 79, 36, 2350000, 27365⟩
private def bonds : List AQInterval := [⟨0, 230, 3, 2081527, 2730088, 5144642264, 4581132503, 0⟩, ⟨1, 244, 3, 2730089, 3152617, 7039664916, 6510224267, 0⟩, ⟨2, 184, 2, 3152618, 3700320, 7599619104, 7460679534, 0⟩, ⟨3, 191, 2, 3700321, 4437393, 15486132370, 15303138790, 0⟩, ⟨4, 253, 2, 4437394, 6000000, 97874500389, 97536474249, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.RegularCache7045.tailRank_79_36)
  | 1 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_88_43)
  | 2 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_68_31, Koala7000.Anchor25QCert.RegularCache7045.tailRank_68_31)
  | 3 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_80_36, Koala7000.Anchor25QCert.RegularCache7045.tailRank_80_36)
  | 4 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.RegularCache7045.tailRank_79_36)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_79_36.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_88_43.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_68_31.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_80_36.symm
  | 4, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_88_43.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | 2 => (223744, 27954928, 9821536, 4146890448)
  | 3 => (296370, 37848225, 15217212, 5657636145)
  | 4 => (487784, 79655026, 27846962, 15450598174)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_274_79_36.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_284_88_43.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_217_68_31.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_217_80_36.symm
  | 4, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_284_88_43.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_70_32, Koala7000.Anchor25QCert.RegularCache7045.tailRank_70_32)
  | 1 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_79_39)
  | 2 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_59_27, Koala7000.Anchor25QCert.RegularCache7045.tailRank_59_27)
  | 3 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.RegularCache7045.tailRank_71_32)
  | 4 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_79_39)
  | _ => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_70_32, Koala7000.Anchor25QCert.RegularCache7045.tailRank_70_32)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_70_32.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_79_39.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_59_27.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_71_32.symm
  | 4, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_79_39.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (288288, 42094338, 13082564, 7383063402)
  | 1 => (376380, 57644360, 19311820, 10531764300)
  | 2 => (159390, 18297664, 6079388, 2508153802)
  | 3 => (219780, 25841200, 10026764, 3570567220)
  | 4 => (376380, 57644360, 19311820, 10531764300)
  | _ => (288288, 42094338, 13082564, 7383063402)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_258_70_32.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_268_79_39.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_201_59_27.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_201_71_32.symm
  | 4, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_268_79_39.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 122 2600 6000000 (383, 122, 58, 2350000) 16 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : RegularBook7045 16 9 4 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨267, 84, 38, 2350000, 18276⟩
  | 1 => ⟨284, 88, 43, 2350000, 20836⟩
  | 2 => ⟨217, 68, 31, 2350000, 22052⟩
  | 3 => ⟨217, 80, 36, 2350000, 26049⟩
  | 4 => ⟨305, 100, 47, 2350000, 27992⟩
  | 5 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨267, 84, 38, 2350000, 18276⟩
private def bonds : List AQInterval := [⟨0, 231, 3, 2212598, 2776555, 25996917655, 25383791339, 0⟩, ⟨1, 245, 3, 2776556, 3187958, 8200558850, 7726164069, 0⟩, ⟨2, 185, 2, 3187959, 3708496, 8400966673, 8260671595, 0⟩, ⟨3, 191, 2, 3708497, 4414230, 15483782370, 15300789279, 0⟩, ⟨4, 266, 2, 4414231, 5426764, 202052131950, 201585611280, 0⟩, ⟨5, 262, 2, 5426765, 6000000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_84_38, Koala7000.Anchor25QCert.RegularCache7045.tailRank_84_38)
  | 1 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_88_43)
  | 2 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_68_31, Koala7000.Anchor25QCert.RegularCache7045.tailRank_68_31)
  | 3 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_80_36, Koala7000.Anchor25QCert.RegularCache7045.tailRank_80_36)
  | 4 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.RegularCache7045.tailRank_100_47)
  | 5 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_84_38, Koala7000.Anchor25QCert.RegularCache7045.tailRank_84_38)
private theorem hyT : ∀ i, i < 6 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_84_38.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_88_43.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_68_31.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_80_36.symm
  | 4, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_100_47.symm
  | 5, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_88_43.symm
  | k + 6, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (414258, 63718135, 22467406, 11627995379)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | 2 => (223744, 27954928, 9821536, 4146890448)
  | 3 => (296370, 37848225, 15217212, 5657636145)
  | 4 => (663552, 117216936, 42927440, 24474067704)
  | 5 => (487784, 79655026, 27846962, 15450598174)
  | _ => (414258, 63718135, 22467406, 11627995379)
private theorem hyS : ∀ i, i < 6 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_267_84_38.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_284_88_43.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_217_68_31.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_217_80_36.symm
  | 4, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_305_100_47.symm
  | 5, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_284_88_43.symm
  | k + 6, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_75_34, Koala7000.Anchor25QCert.RegularCache7045.tailRank_75_34)
  | 1 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_79_39)
  | 2 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_59_27, Koala7000.Anchor25QCert.RegularCache7045.tailRank_59_27)
  | 3 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.RegularCache7045.tailRank_71_32)
  | 4 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_91_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_91_43)
  | 5 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_79_39)
  | _ => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_75_34, Koala7000.Anchor25QCert.RegularCache7045.tailRank_75_34)
private theorem hpT : ∀ i, decide (i < 6) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_79_39.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_59_27.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_71_32.symm
  | 4, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_91_43.symm
  | 5, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_79_39.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (313845, 44932265, 15214255, 7663894735)
  | 1 => (374740, 57204840, 19225720, 10413972940)
  | 2 => (158466, 18111940, 6043310, 2470823278)
  | 3 => (218460, 25575880, 9964768, 3517237900)
  | 4 => (524986, 87151988, 30939942, 17156405574)
  | 5 => (374740, 57204840, 19225720, 10413972940)
  | _ => (313845, 44932265, 15214255, 7663894735)
private theorem hpS : ∀ i, decide (i < 6) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_250_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_267_79_39.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_200_59_27.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_200_71_32.symm
  | 4, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_288_91_43.symm
  | 5, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_267_79_39.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 6 book 122 2600 6000000 (383, 122, 58, 2350000) 17 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 6)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : RegularBook7045 17 9 4 :=
  ⟨6, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨267, 84, 38, 2350000, 18245⟩
  | 1 => ⟨284, 88, 43, 2350000, 21267⟩
  | 2 => ⟨217, 68, 31, 2350000, 22031⟩
  | 3 => ⟨217, 80, 36, 2350000, 24147⟩
  | 4 => ⟨305, 100, 47, 2350000, 28440⟩
  | 5 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨267, 84, 38, 2350000, 18245⟩
private def bonds : List AQInterval := [⟨0, 233, 3, 2343669, 2911358, 11206319871, 10608380146, 0⟩, ⟨1, 247, 3, 2911359, 3290487, 0, 0, 0⟩, ⟨2, 186, 2, 3290488, 3794206, 1085419104, 947835042, 0⟩, ⟨3, 193, 2, 3794207, 4535815, 6177782370, 5996725719, 0⟩, ⟨4, 267, 2, 4535816, 5444305, 183703337078, 183243142112, 0⟩, ⟨5, 263, 2, 5444306, 6000000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_84_38, Koala7000.Anchor25QCert.RegularCache7045.tailRank_84_38)
  | 1 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_88_43)
  | 2 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_68_31, Koala7000.Anchor25QCert.RegularCache7045.tailRank_68_31)
  | 3 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_80_36, Koala7000.Anchor25QCert.RegularCache7045.tailRank_80_36)
  | 4 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.RegularCache7045.tailRank_100_47)
  | 5 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_84_38, Koala7000.Anchor25QCert.RegularCache7045.tailRank_84_38)
private theorem hyT : ∀ i, i < 6 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_84_38.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_88_43.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_68_31.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_80_36.symm
  | 4, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_100_47.symm
  | 5, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_88_43.symm
  | k + 6, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (414258, 63718135, 22467406, 11627995379)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | 2 => (223744, 27954928, 9821536, 4146890448)
  | 3 => (296370, 37848225, 15217212, 5657636145)
  | 4 => (663552, 117216936, 42927440, 24474067704)
  | 5 => (487784, 79655026, 27846962, 15450598174)
  | _ => (414258, 63718135, 22467406, 11627995379)
private theorem hyS : ∀ i, i < 6 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_267_84_38.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_284_88_43.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_217_68_31.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_217_80_36.symm
  | 4, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_305_100_47.symm
  | 5, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_284_88_43.symm
  | k + 6, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_75_34, Koala7000.Anchor25QCert.RegularCache7045.tailRank_75_34)
  | 1 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_79_39)
  | 2 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_59_27, Koala7000.Anchor25QCert.RegularCache7045.tailRank_59_27)
  | 3 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.RegularCache7045.tailRank_71_32)
  | 4 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_91_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_91_43)
  | 5 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_79_39)
  | _ => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_75_34, Koala7000.Anchor25QCert.RegularCache7045.tailRank_75_34)
private theorem hpT : ∀ i, decide (i < 6) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_79_39.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_59_27.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_71_32.symm
  | 4, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_91_43.symm
  | 5, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_79_39.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (312375, 44564765, 15141280, 7572019735)
  | 1 => (373100, 56766960, 19139620, 10297058980)
  | 2 => (157542, 17927140, 6007232, 2433863278)
  | 3 => (217140, 25311880, 9902772, 3464437900)
  | 4 => (522830, 86531060, 30809680, 16977578310)
  | 5 => (373100, 56766960, 19139620, 10297058980)
  | _ => (312375, 44564765, 15141280, 7572019735)
private theorem hpS : ∀ i, decide (i < 6) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_249_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_266_79_39.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_199_59_27.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_199_71_32.symm
  | 4, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_287_91_43.symm
  | 5, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_266_79_39.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 6 book 122 2600 6000000 (383, 122, 58, 2350000) 18 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 6)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : RegularBook7045 18 9 4 :=
  ⟨6, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2350000, 15680⟩
  | 1 => ⟨300, 93, 43, 2350000, 19881⟩
  | 2 => ⟨217, 68, 31, 2350000, 22947⟩
  | 3 => ⟨217, 80, 36, 2350000, 24288⟩
  | 4 => ⟨191, 71, 32, 2350000, 31114⟩
  | _ => ⟨284, 88, 43, 2350000, 15680⟩
private def bonds : List AQInterval := [⟨0, 248, 3, 2474740, 2982346, 46870887268, 46145554701, 0⟩, ⟨1, 260, 3, 2982347, 3371395, 35262992606, 34427791841, 0⟩, ⟨2, 186, 2, 3371396, 3843633, 1085419104, 947835042, 0⟩, ⟨3, 193, 2, 3843634, 4575805, 6170732370, 5989677186, 0⟩, ⟨4, 156, 1, 4575806, 6000000, 59382024034, 59308070119, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_88_43)
  | 1 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_93_43)
  | 2 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_68_31, Koala7000.Anchor25QCert.RegularCache7045.tailRank_68_31)
  | 3 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_80_36, Koala7000.Anchor25QCert.RegularCache7045.tailRank_80_36)
  | 4 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.RegularCache7045.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_88_43)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_93_43.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_68_31.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_80_36.symm
  | 4, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_71_32.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (571098, 98518706, 34375264, 20185283404)
  | 2 => (223744, 27954928, 9821536, 4146890448)
  | 3 => (296370, 37848225, 15217212, 5657636145)
  | 4 => (206580, 23247400, 9406804, 3060776620)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_284_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_300_93_43.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_217_68_31.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_217_80_36.symm
  | 4, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_191_71_32.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_79_39)
  | 1 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_84_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_84_39)
  | 2 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_59_27, Koala7000.Anchor25QCert.RegularCache7045.tailRank_59_27)
  | 3 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.RegularCache7045.tailRank_71_32)
  | 4 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_62_28, Koala7000.Anchor25QCert.RegularCache7045.tailRank_62_28)
  | _ => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_79_39)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_79_39.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_84_39.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_59_27.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_71_32.symm
  | 4, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_62_28.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (371460, 56330720, 19053520, 10181019140)
  | 1 => (441600, 71033660, 24030520, 13613931380)
  | 2 => (156618, 17743264, 5971154, 2397271954)
  | 3 => (215820, 25049200, 9840776, 3412164580)
  | 4 => (144130, 14541905, 5734750, 1721713035)
  | _ => (371460, 56330720, 19053520, 10181019140)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_265_79_39.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_281_84_39.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_198_59_27.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_198_71_32.symm
  | 4, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_172_62_28.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 122 2600 6000000 (383, 122, 58, 2350000) 19 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : RegularBook7045 19 9 4 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2350000, 18537⟩
  | 1 => ⟨300, 93, 43, 2350000, 20100⟩
  | 2 => ⟨305, 100, 47, 2350000, 19515⟩
  | 3 => ⟨223, 83, 38, 2350000, 24353⟩
  | 4 => ⟨305, 100, 47, 2350000, 28655⟩
  | 5 => ⟨284, 88, 43, 2350000, 45123⟩
  | _ => ⟨284, 88, 43, 2350000, 18537⟩
private def bonds : List AQInterval := [⟨0, 249, 3, 2605811, 3145822, 31914366556, 31192304494, 0⟩, ⟨1, 263, 3, 3145823, 3553210, 17966992606, 17374974833, 0⟩, ⟨2, 275, 3, 3553211, 4045218, 29606351772, 28965357369, 0⟩, ⟨3, 200, 2, 4045219, 4870581, 11098641463, 10896557323, 0⟩, ⟨4, 271, 2, 4870582, 5862023, 153303737078, 152849867816, 0⟩, ⟨5, 261, 2, 5862024, 6000000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_88_43)
  | 1 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_93_43)
  | 2 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.RegularCache7045.tailRank_100_47)
  | 3 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_83_38, Koala7000.Anchor25QCert.RegularCache7045.tailRank_83_38)
  | 4 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.RegularCache7045.tailRank_100_47)
  | 5 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_88_43)
private theorem hyT : ∀ i, i < 6 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_93_43.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_100_47.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_83_38.symm
  | 4, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_100_47.symm
  | 5, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_88_43.symm
  | k + 6, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (571098, 98518706, 34375264, 20185283404)
  | 2 => (663552, 117216936, 42927440, 24474067704)
  | 3 => (327405, 43027595, 17461470, 6612745295)
  | 4 => (663552, 117216936, 42927440, 24474067704)
  | 5 => (487784, 79655026, 27846962, 15450598174)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 6 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_284_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_300_93_43.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_305_100_47.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_223_83_38.symm
  | 4, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_305_100_47.symm
  | 5, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_284_88_43.symm
  | k + 6, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_79_39)
  | 1 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_84_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_84_39)
  | 2 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_91_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_91_43)
  | 3 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_74_34, Koala7000.Anchor25QCert.RegularCache7045.tailRank_74_34)
  | 4 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_91_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_91_43)
  | 5 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_79_39)
  | _ => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_79_39)
private theorem hpT : ∀ i, decide (i < 6) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_79_39.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_84_39.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_91_43.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_74_34.symm
  | 4, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_91_43.symm
  | 5, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_79_39.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (369820, 55896120, 18967420, 10065850140)
  | 1 => (439760, 70516620, 23928020, 13468643140)
  | 2 => (518518, 85295672, 30549156, 16623638570)
  | 3 => (239645, 28583765, 11401180, 3995147625)
  | 4 => (518518, 85295672, 30549156, 16623638570)
  | 5 => (369820, 55896120, 18967420, 10065850140)
  | _ => (369820, 55896120, 18967420, 10065850140)
private theorem hpS : ∀ i, decide (i < 6) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_264_79_39.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_280_84_39.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_285_91_43.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_203_74_34.symm
  | 4, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_285_91_43.symm
  | 5, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_264_79_39.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 6 book 122 2600 6000000 (383, 122, 58, 2350000) 20 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 6)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : RegularBook7045 20 9 4 :=
  ⟨6, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2350000, 18606⟩
  | 1 => ⟨300, 93, 43, 2350000, 20645⟩
  | 2 => ⟨217, 80, 36, 2350000, 22897⟩
  | 3 => ⟨223, 83, 38, 2350000, 24225⟩
  | 4 => ⟨305, 100, 47, 2350000, 29629⟩
  | _ => ⟨284, 88, 43, 2350000, 18606⟩
private def bonds : List AQInterval := [⟨0, 251, 3, 2736882, 3281383, 15299872573, 14592304106, 0⟩, ⟨1, 265, 3, 3281384, 3695378, 0, 0, 0⟩, ⟨2, 190, 2, 3695379, 4203060, 13805885635, 13624838275, 0⟩, ⟨3, 202, 2, 4203061, 5073258, 981891463, 781912468, 0⟩, ⟨4, 273, 2, 5073259, 6000000, 138103937078, 137653230668, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_88_43)
  | 1 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_93_43)
  | 2 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_80_36, Koala7000.Anchor25QCert.RegularCache7045.tailRank_80_36)
  | 3 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_83_38, Koala7000.Anchor25QCert.RegularCache7045.tailRank_83_38)
  | 4 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.RegularCache7045.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_88_43)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_93_43.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_80_36.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_83_38.symm
  | 4, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_100_47.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (571098, 98518706, 34375264, 20185283404)
  | 2 => (296370, 37848225, 15217212, 5657636145)
  | 3 => (327405, 43027595, 17461470, 6612745295)
  | 4 => (663552, 117216936, 42927440, 24474067704)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_284_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_300_93_43.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_217_80_36.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_223_83_38.symm
  | 4, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_305_100_47.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_79_39)
  | 1 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_84_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_84_39)
  | 2 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.RegularCache7045.tailRank_71_32)
  | 3 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_74_34, Koala7000.Anchor25QCert.RegularCache7045.tailRank_74_34)
  | 4 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_91_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_91_43)
  | _ => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_79_39)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_79_39.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_84_39.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_71_32.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_74_34.symm
  | 4, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_91_43.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (368180, 55463160, 18881320, 9951548700)
  | 1 => (437920, 70001420, 23825520, 13324387140)
  | 2 => (213180, 24527800, 9716784, 3309187420)
  | 3 => (238210, 28292460, 11330830, 3936012710)
  | 4 => (516362, 84681212, 30418894, 16448517470)
  | _ => (368180, 55463160, 18881320, 9951548700)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_263_79_39.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_279_84_39.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_196_71_32.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_202_74_34.symm
  | 4, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_284_91_43.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 122 2600 6000000 (383, 122, 58, 2350000) 21 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : RegularBook7045 21 9 4 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2350000, 18062⟩
  | 1 => ⟨300, 93, 43, 2350000, 21017⟩
  | 2 => ⟨217, 80, 36, 2350000, 22544⟩
  | 3 => ⟨223, 83, 38, 2350000, 25172⟩
  | 4 => ⟨305, 100, 47, 2350000, 30172⟩
  | _ => ⟨284, 88, 43, 2350000, 18062⟩
private def bonds : List AQInterval := [⟨0, 253, 3, 2867953, 3376094, 0, 0, 0⟩, ⟨1, 267, 3, 3376095, 3784430, 2182035889, 1632922335, 0⟩, ⟨2, 191, 2, 3784431, 4344916, 2911288909, 2734109539, 0⟩, ⟨3, 203, 2, 4344917, 5198705, 0, 0, 0⟩, ⟨4, 274, 2, 5198706, 6000000, 119773942214, 119329561508, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_88_43)
  | 1 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_93_43)
  | 2 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_80_36, Koala7000.Anchor25QCert.RegularCache7045.tailRank_80_36)
  | 3 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_83_38, Koala7000.Anchor25QCert.RegularCache7045.tailRank_83_38)
  | 4 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.RegularCache7045.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_88_43)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_93_43.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_80_36.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_83_38.symm
  | 4, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_100_47.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (571098, 98518706, 34375264, 20185283404)
  | 2 => (296370, 37848225, 15217212, 5657636145)
  | 3 => (327405, 43027595, 17461470, 6612745295)
  | 4 => (663552, 117216936, 42927440, 24474067704)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_284_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_300_93_43.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_217_80_36.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_223_83_38.symm
  | 4, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_305_100_47.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_79_39)
  | 1 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_84_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_84_39)
  | 2 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.RegularCache7045.tailRank_71_32)
  | 3 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_74_34, Koala7000.Anchor25QCert.RegularCache7045.tailRank_74_34)
  | 4 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_91_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_91_43)
  | _ => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_79_39)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_79_39.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_84_39.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_71_32.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_74_34.symm
  | 4, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_91_43.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (366540, 55031840, 18795220, 9838111540)
  | 1 => (436080, 69488060, 23723020, 13181159700)
  | 2 => (211860, 24269080, 9654788, 3258478300)
  | 3 => (236775, 28002590, 11260480, 3877458970)
  | 4 => (514206, 84068908, 30288632, 16274623134)
  | _ => (366540, 55031840, 18795220, 9838111540)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_262_79_39.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_278_84_39.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_195_71_32.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_201_74_34.symm
  | 4, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_283_91_43.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 122 2600 6000000 (383, 122, 58, 2350000) 22 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : RegularBook7045 22 9 4 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 2350000, 16910⟩
  | 1 => ⟨305, 100, 47, 2350000, 19514⟩
  | 2 => ⟨223, 83, 38, 2350000, 21551⟩
  | 3 => ⟨267, 84, 38, 2350000, 24910⟩
  | 4 => ⟨284, 88, 43, 2350000, 32956⟩
  | _ => ⟨300, 93, 43, 2350000, 16910⟩
private def bonds : List AQInterval := [⟨0, 267, 3, 2999024, 3498315, 45765556835, 44918232582, 0⟩, ⟨1, 273, 3, 3498316, 3943018, 25242417180, 24518871769, 0⟩, ⟨2, 198, 2, 3943019, 4601809, 7317498479, 7119631964, 0⟩, ⟨3, 239, 2, 4601810, 5378948, 38574712960, 38304073465, 0⟩, ⟨4, 259, 2, 5378949, 6000000, 15998174588, 15689019008, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_93_43)
  | 1 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.RegularCache7045.tailRank_100_47)
  | 2 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_83_38, Koala7000.Anchor25QCert.RegularCache7045.tailRank_83_38)
  | 3 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_84_38, Koala7000.Anchor25QCert.RegularCache7045.tailRank_84_38)
  | 4 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_93_43)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_100_47.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_83_38.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_84_38.symm
  | 4, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_88_43.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (663552, 117216936, 42927440, 24474067704)
  | 2 => (327405, 43027595, 17461470, 6612745295)
  | 3 => (414258, 63718135, 22467406, 11627995379)
  | 4 => (487784, 79655026, 27846962, 15450598174)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_300_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_305_100_47.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_223_83_38.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_267_84_38.symm
  | 4, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_284_88_43.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_84_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_84_39)
  | 1 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_91_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_91_43)
  | 2 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_74_34, Koala7000.Anchor25QCert.RegularCache7045.tailRank_74_34)
  | 3 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_75_34, Koala7000.Anchor25QCert.RegularCache7045.tailRank_75_34)
  | 4 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_79_39)
  | _ => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_84_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_84_39)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_84_39.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_91_43.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_74_34.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_79_39.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (434240, 68976540, 23620520, 13038957140)
  | 1 => (512050, 83458760, 30158370, 16101951250)
  | 2 => (235340, 27714155, 11190130, 3819483535)
  | 3 => (305025, 42749315, 14776405, 7123588885)
  | 4 => (364900, 54602160, 18709120, 9725535380)
  | _ => (434240, 68976540, 23620520, 13038957140)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_277_84_39.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_282_91_43.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_200_74_34.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_244_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_261_79_39.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 122 2600 6000000 (383, 122, 58, 2350000) 23 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : RegularBook7045 23 9 4 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 2350000, 17840⟩
  | 1 => ⟨305, 100, 47, 2350000, 19781⟩
  | 2 => ⟨223, 83, 38, 2350000, 22034⟩
  | 3 => ⟨274, 79, 36, 2350000, 28011⟩
  | 4 => ⟨284, 88, 43, 2350000, 33508⟩
  | _ => ⟨300, 93, 43, 2350000, 17840⟩
private def bonds : List AQInterval := [⟨0, 269, 3, 3130095, 3664410, 26966294934, 26122882527, 0⟩, ⟨1, 276, 3, 3664411, 4125655, 4976017180, 4251096801, 0⟩, ⟨2, 200, 2, 4125656, 4883191, 0, 0, 0⟩, ⟨3, 246, 2, 4883192, 5445079, 7418455088, 7174899347, 0⟩, ⟨4, 259, 2, 5445080, 6000000, 15998174588, 15689019008, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_93_43)
  | 1 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.RegularCache7045.tailRank_100_47)
  | 2 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_83_38, Koala7000.Anchor25QCert.RegularCache7045.tailRank_83_38)
  | 3 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.RegularCache7045.tailRank_79_36)
  | 4 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_93_43)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_100_47.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_83_38.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_79_36.symm
  | 4, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_88_43.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (663552, 117216936, 42927440, 24474067704)
  | 2 => (327405, 43027595, 17461470, 6612745295)
  | 3 => (383394, 59872956, 19610370, 11174625374)
  | 4 => (487784, 79655026, 27846962, 15450598174)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_300_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_305_100_47.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_223_83_38.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_274_79_36.symm
  | 4, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_284_88_43.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_84_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_84_39)
  | 1 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_91_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_91_43)
  | 2 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_74_34, Koala7000.Anchor25QCert.RegularCache7045.tailRank_74_34)
  | 3 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_70_32, Koala7000.Anchor25QCert.RegularCache7045.tailRank_70_32)
  | 4 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_79_39)
  | _ => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_84_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_84_39)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_84_39.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_91_43.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_74_34.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_70_32.symm
  | 4, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_79_39.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (432400, 68466860, 23518020, 12897775780)
  | 1 => (509894, 82850768, 30028108, 15930497506)
  | 2 => (233905, 27427155, 11119780, 3762083535)
  | 3 => (277992, 39474006, 12605340, 6716134854)
  | 4 => (363260, 54174120, 18623020, 9613816940)
  | _ => (432400, 68466860, 23518020, 12897775780)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_276_84_39.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_281_91_43.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_199_74_34.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_250_70_32.symm
  | 4, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_260_79_39.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 122 2600 6000000 (383, 122, 58, 2350000) 24 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : RegularBook7045 24 9 4 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 2350000, 18983⟩
  | 1 => ⟨305, 100, 47, 2350000, 20985⟩
  | 2 => ⟨223, 83, 38, 2350000, 21139⟩
  | 3 => ⟨284, 88, 43, 2350000, 29457⟩
  | 4 => ⟨284, 88, 43, 2350000, 34609⟩
  | _ => ⟨300, 93, 43, 2350000, 18983⟩
private def bonds : List AQInterval := [⟨0, 270, 3, 3261166, 3795133, 6663465778, 5852875222, 0⟩, ⟨1, 278, 3, 3795134, 4252302, 0, 0, 0⟩, ⟨2, 202, 2, 4252303, 5025646, 746891463, 546961368, 0⟩, ⟨3, 254, 2, 5025647, 5593224, 37065928633, 36754367173, 0⟩, ⟨4, 260, 2, 5593225, 6000000, 2379928633, 2075584813, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_93_43)
  | 1 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.RegularCache7045.tailRank_100_47)
  | 2 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_83_38, Koala7000.Anchor25QCert.RegularCache7045.tailRank_83_38)
  | 3 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_88_43)
  | 4 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_93_43)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_100_47.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_83_38.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_88_43.symm
  | 4, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_88_43.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (663552, 117216936, 42927440, 24474067704)
  | 2 => (327405, 43027595, 17461470, 6612745295)
  | 3 => (487784, 79655026, 27846962, 15450598174)
  | 4 => (487784, 79655026, 27846962, 15450598174)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_300_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_305_100_47.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_223_83_38.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_284_88_43.symm
  | 4, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_284_88_43.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_84_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_84_39)
  | 1 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_91_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_91_43)
  | 2 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_74_34, Koala7000.Anchor25QCert.RegularCache7045.tailRank_74_34)
  | 3 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_79_39)
  | 4 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_79_39)
  | _ => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_84_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_84_39)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_84_39.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_91_43.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_74_34.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_79_39.symm
  | 4, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_79_39.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (430560, 67959020, 23415520, 12757611940)
  | 1 => (507738, 82244932, 29897846, 15760257590)
  | 2 => (232470, 27141590, 11049430, 3705256100)
  | 3 => (361620, 53747720, 18536920, 9502952940)
  | 4 => (361620, 53747720, 18536920, 9502952940)
  | _ => (430560, 67959020, 23415520, 12757611940)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_275_84_39.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_280_91_43.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_198_74_34.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_259_79_39.symm
  | 4, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_259_79_39.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 122 2600 6000000 (383, 122, 58, 2350000) 25 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : RegularBook7045 25 9 4 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p25

namespace p26
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 2350000, 11097⟩
  | 1 => ⟨217, 80, 36, 2350000, 19741⟩
  | 2 => ⟨223, 83, 38, 2350000, 21657⟩
  | 3 => ⟨284, 88, 43, 2350000, 28078⟩
  | 4 => ⟨284, 88, 43, 2350000, 36301⟩
  | _ => ⟨305, 100, 47, 2350000, 11097⟩
private def bonds : List AQInterval := [⟨0, 279, 3, 3392237, 3904859, 37107519837, 36126367117, 0⟩, ⟨1, 192, 2, 3904860, 4352432, 4264885635, 4085823615, 0⟩, ⟨2, 203, 2, 4352433, 5132625, 0, 0, 0⟩, ⟨3, 256, 2, 5132626, 5765397, 41183120545, 40866747325, 0⟩, ⟨4, 261, 2, 5765398, 6000000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.RegularCache7045.tailRank_100_47)
  | 1 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_80_36, Koala7000.Anchor25QCert.RegularCache7045.tailRank_80_36)
  | 2 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_83_38, Koala7000.Anchor25QCert.RegularCache7045.tailRank_83_38)
  | 3 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_88_43)
  | 4 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.RegularCache7045.tailRank_100_47)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_80_36.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_83_38.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_88_43.symm
  | 4, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_88_43.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (296370, 37848225, 15217212, 5657636145)
  | 2 => (327405, 43027595, 17461470, 6612745295)
  | 3 => (487784, 79655026, 27846962, 15450598174)
  | 4 => (487784, 79655026, 27846962, 15450598174)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_305_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_217_80_36.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_223_83_38.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_284_88_43.symm
  | 4, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_284_88_43.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_91_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_91_43)
  | 1 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.RegularCache7045.tailRank_71_32)
  | 2 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_74_34, Koala7000.Anchor25QCert.RegularCache7045.tailRank_74_34)
  | 3 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_79_39)
  | 4 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_79_39)
  | _ => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_91_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_91_43)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_91_43.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_74_34.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_79_39.symm
  | 4, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_79_39.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (505582, 81641252, 29767584, 15591227190)
  | 1 => (206580, 23247400, 9406804, 3060776620)
  | 2 => (231035, 26857460, 10979080, 3648998360)
  | 3 => (359980, 53322960, 18450820, 9392940100)
  | 4 => (359980, 53322960, 18450820, 9392940100)
  | _ => (505582, 81641252, 29767584, 15591227190)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 26) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_279_91_43.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_191_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_197_74_34.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_258_79_39.symm
  | 4, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_258_79_39.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 122 2600 6000000 (383, 122, 58, 2350000) 26 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : RegularBook7045 26 9 4 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p26

namespace p27
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 2350000, 18665⟩
  | 1 => ⟨223, 83, 38, 2350000, 20171⟩
  | 2 => ⟨267, 84, 38, 2350000, 21869⟩
  | 3 => ⟨284, 88, 43, 2350000, 30082⟩
  | _ => ⟨305, 100, 47, 2350000, 18665⟩
private def bonds : List AQInterval := [⟨0, 279, 3, 3523308, 4100339, 36736952900, 35755877289, 0⟩, ⟨1, 199, 2, 4100340, 4712539, 8743944966, 8541902933, 0⟩, ⟨2, 240, 2, 4712540, 5436820, 26434616614, 26168290099, 0⟩, ⟨3, 259, 2, 5436821, 6000000, 15998174588, 15689019008, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.RegularCache7045.tailRank_100_47)
  | 1 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_83_38, Koala7000.Anchor25QCert.RegularCache7045.tailRank_83_38)
  | 2 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_84_38, Koala7000.Anchor25QCert.RegularCache7045.tailRank_84_38)
  | 3 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.RegularCache7045.tailRank_100_47)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_83_38.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_84_38.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_88_43.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (327405, 43027595, 17461470, 6612745295)
  | 2 => (414258, 63718135, 22467406, 11627995379)
  | 3 => (487784, 79655026, 27846962, 15450598174)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_305_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_223_83_38.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_267_84_38.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_284_88_43.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_91_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_91_43)
  | 1 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_74_34, Koala7000.Anchor25QCert.RegularCache7045.tailRank_74_34)
  | 2 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_75_34, Koala7000.Anchor25QCert.RegularCache7045.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_79_39)
  | _ => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_91_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_91_43)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_91_43.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_74_34.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_79_39.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (503426, 81039728, 29637322, 15423401994)
  | 1 => (229600, 26574765, 10908730, 3593307445)
  | 2 => (299145, 41323415, 14484505, 6777800785)
  | 3 => (358340, 52899840, 18364720, 9283775140)
  | _ => (503426, 81039728, 29637322, 15423401994)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 27) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_278_91_43.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_196_74_34.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_240_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_257_79_39.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 122 2600 6000000 (383, 122, 58, 2350000) 27 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : RegularBook7045 27 9 4 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p27

namespace p28
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 2350000, 20469⟩
  | 1 => ⟨223, 83, 38, 2350000, 21032⟩
  | 2 => ⟨274, 91, 42, 2350000, 23582⟩
  | 3 => ⟨284, 88, 43, 2350000, 30527⟩
  | _ => ⟨305, 100, 47, 2350000, 20469⟩
private def bonds : List AQInterval := [⟨0, 280, 3, 3654379, 4255577, 12545336416, 11604058983, 0⟩, ⟨1, 201, 2, 4255578, 4937507, 0, 0, 0⟩, ⟨2, 247, 2, 4937508, 5558282, 49079118026, 48759869975, 0⟩, ⟨3, 260, 2, 5558283, 6000000, 2379928633, 2075584813, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.RegularCache7045.tailRank_100_47)
  | 1 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_83_38, Koala7000.Anchor25QCert.RegularCache7045.tailRank_83_38)
  | 2 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_91_42, Koala7000.Anchor25QCert.RegularCache7045.tailRank_91_42)
  | 3 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.RegularCache7045.tailRank_100_47)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_83_38.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_91_42.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_88_43.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (327405, 43027595, 17461470, 6612745295)
  | 2 => (493425, 78435225, 28994427, 14722882875)
  | 3 => (487784, 79655026, 27846962, 15450598174)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_305_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_223_83_38.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_274_91_42.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_284_88_43.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_91_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_91_43)
  | 1 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_74_34, Koala7000.Anchor25QCert.RegularCache7045.tailRank_74_34)
  | 2 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_82_38, Koala7000.Anchor25QCert.RegularCache7045.tailRank_82_38)
  | 3 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_79_39)
  | _ => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_91_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_91_43)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_91_43.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_74_34.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_82_38.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_79_39.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (501270, 80440360, 29507060, 15256777690)
  | 1 => (228165, 26293505, 10838380, 3538180485)
  | 2 => (361530, 51620400, 19138210, 8702185050)
  | 3 => (356700, 52478360, 18278620, 9175454780)
  | _ => (501270, 80440360, 29507060, 15256777690)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 28) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_277_91_43.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_195_74_34.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_246_82_38.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_256_79_39.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 122 2600 6000000 (383, 122, 58, 2350000) 28 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : RegularBook7045 28 9 4 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p28

namespace p29
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 2350000, 21531⟩
  | 1 => ⟨223, 83, 38, 2350000, 22152⟩
  | 2 => ⟨274, 91, 42, 2350000, 23440⟩
  | 3 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨305, 100, 47, 2350000, 21531⟩
private def bonds : List AQInterval := [⟨0, 282, 3, 3785450, 4360228, 0, 0, 0⟩, ⟨1, 202, 2, 4360229, 5035061, 0, 0, 0⟩, ⟨2, 248, 2, 5035062, 5735621, 34363422293, 34049322923, 0⟩, ⟨3, 269, 2, 5735622, 6000000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.RegularCache7045.tailRank_100_47)
  | 1 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_83_38, Koala7000.Anchor25QCert.RegularCache7045.tailRank_83_38)
  | 2 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_91_42, Koala7000.Anchor25QCert.RegularCache7045.tailRank_91_42)
  | 3 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.RegularCache7045.tailRank_100_47)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_83_38.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_91_42.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_88_43.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (327405, 43027595, 17461470, 6612745295)
  | 2 => (493425, 78435225, 28994427, 14722882875)
  | 3 => (487784, 79655026, 27846962, 15450598174)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_305_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_223_83_38.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_274_91_42.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_284_88_43.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_91_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_91_43)
  | 1 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_74_34, Koala7000.Anchor25QCert.RegularCache7045.tailRank_74_34)
  | 2 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_82_38, Koala7000.Anchor25QCert.RegularCache7045.tailRank_82_38)
  | 3 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_79_39)
  | _ => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_91_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_91_43)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_91_43.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_74_34.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_82_38.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_79_39.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (499114, 79843148, 29376798, 15091349966)
  | 1 => (226730, 26013680, 10768030, 3483614610)
  | 2 => (359775, 51188670, 19042790, 8595979470)
  | 3 => (355060, 52058520, 18192520, 9067975740)
  | _ => (499114, 79843148, 29376798, 15091349966)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 29) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_276_91_43.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_194_74_34.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_245_82_38.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_255_79_39.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 122 2600 6000000 (383, 122, 58, 2350000) 29 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : RegularBook7045 29 9 4 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p29

namespace p30
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 2350000, 19472⟩
  | 1 => ⟨223, 83, 38, 2350000, 22310⟩
  | 2 => ⟨274, 91, 42, 2350000, 22061⟩
  | 3 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨305, 100, 47, 2350000, 19472⟩
private def bonds : List AQInterval := [⟨0, 286, 3, 3916521, 4371908, 0, 0, 0⟩, ⟨1, 202, 2, 4371909, 5022690, 0, 0, 0⟩, ⟨2, 248, 2, 5022691, 5694494, 34361072293, 34046973412, 0⟩, ⟨3, 269, 2, 5694495, 6000000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.RegularCache7045.tailRank_100_47)
  | 1 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_83_38, Koala7000.Anchor25QCert.RegularCache7045.tailRank_83_38)
  | 2 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_91_42, Koala7000.Anchor25QCert.RegularCache7045.tailRank_91_42)
  | 3 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.RegularCache7045.tailRank_100_47)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_83_38.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_91_42.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_88_43.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (327405, 43027595, 17461470, 6612745295)
  | 2 => (493425, 78435225, 28994427, 14722882875)
  | 3 => (487784, 79655026, 27846962, 15450598174)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_305_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_223_83_38.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_274_91_42.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_284_88_43.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_91_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_91_43)
  | 1 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_74_34, Koala7000.Anchor25QCert.RegularCache7045.tailRank_74_34)
  | 2 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_82_38, Koala7000.Anchor25QCert.RegularCache7045.tailRank_82_38)
  | 3 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_79_39)
  | _ => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_91_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_91_43)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_91_43.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_74_34.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_82_38.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_79_39.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (496958, 79248092, 29246536, 14927114510)
  | 1 => (225295, 25735290, 10697680, 3429606950)
  | 2 => (358020, 50758695, 18947370, 8490635595)
  | 3 => (353420, 51640320, 18106420, 8961334740)
  | _ => (496958, 79248092, 29246536, 14927114510)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 30) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_275_91_43.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_193_74_34.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_244_82_38.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_254_79_39.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 122 2600 6000000 (383, 122, 58, 2350000) 30 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : RegularBook7045 30 9 4 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p30

namespace p31
private def book : Nat → BankSpec
  | 0 => ⟨217, 75, 34, 2350000, 1284⟩
  | 1 => ⟨217, 80, 36, 2350000, 2754⟩
  | 2 => ⟨217, 80, 36, 2350000, 9304⟩
  | 3 => ⟨223, 83, 38, 2350000, 22028⟩
  | 4 => ⟨284, 88, 43, 2350000, 23994⟩
  | 5 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨217, 75, 34, 2350000, 1284⟩
private def bonds : List AQInterval := [⟨0, 205, 2, 4047592, 4148515, 0, 0, 0⟩, ⟨1, 204, 2, 4148516, 4249438, 0, 0, 0⟩, ⟨2, 202, 2, 4249439, 4451284, 0, 0, 0⟩, ⟨3, 204, 2, 4451285, 5125337, 0, 0, 0⟩, ⟨4, 255, 2, 5125338, 5599599, 39122174588, 38808207248, 0⟩, ⟨5, 269, 2, 5599600, 6000000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_75_34, Koala7000.Anchor25QCert.RegularCache7045.tailRank_75_34)
  | 1 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_80_36, Koala7000.Anchor25QCert.RegularCache7045.tailRank_80_36)
  | 2 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_80_36, Koala7000.Anchor25QCert.RegularCache7045.tailRank_80_36)
  | 3 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_83_38, Koala7000.Anchor25QCert.RegularCache7045.tailRank_83_38)
  | 4 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_88_43)
  | 5 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_75_34, Koala7000.Anchor25QCert.RegularCache7045.tailRank_75_34)
private theorem hyT : ∀ i, i < 6 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_80_36.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_80_36.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_83_38.symm
  | 4, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_88_43.symm
  | 5, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_88_43.symm
  | k + 6, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (265335, 33580925, 12806080, 5003282935)
  | 1 => (296370, 37848225, 15217212, 5657636145)
  | 2 => (296370, 37848225, 15217212, 5657636145)
  | 3 => (327405, 43027595, 17461470, 6612745295)
  | 4 => (487784, 79655026, 27846962, 15450598174)
  | 5 => (487784, 79655026, 27846962, 15450598174)
  | _ => (265335, 33580925, 12806080, 5003282935)
private theorem hyS : ∀ i, i < 6 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_217_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_217_80_36.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_217_80_36.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_223_83_38.symm
  | 4, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_284_88_43.symm
  | 5, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_284_88_43.symm
  | k + 6, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_66_30, Koala7000.Anchor25QCert.RegularCache7045.tailRank_66_30)
  | 1 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.RegularCache7045.tailRank_71_32)
  | 2 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.RegularCache7045.tailRank_71_32)
  | 3 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_74_34, Koala7000.Anchor25QCert.RegularCache7045.tailRank_74_34)
  | 4 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_79_39)
  | 5 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_79_39)
  | _ => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_66_30, Koala7000.Anchor25QCert.RegularCache7045.tailRank_66_30)
private theorem hpT : ∀ i, decide (i < 6) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_66_30.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_71_32.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_74_34.symm
  | 4, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_79_39.symm
  | 5, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_79_39.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (176638, 19230602, 7492266, 2459782792)
  | 1 => (199980, 22000000, 9096824, 2825004820)
  | 2 => (199980, 22000000, 9096824, 2825004820)
  | 3 => (223860, 25458335, 10627330, 3376154635)
  | 4 => (351780, 51223760, 18020320, 8855528500)
  | 5 => (351780, 51223760, 18020320, 8855528500)
  | _ => (176638, 19230602, 7492266, 2459782792)
private theorem hpS : ∀ i, decide (i < 6) = true → pS i = let b := book i; statsWU (b.D - 31) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_186_66_30.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_186_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_186_71_32.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_192_74_34.symm
  | 4, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_253_79_39.symm
  | 5, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_253_79_39.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 6 book 122 2600 6000000 (383, 122, 58, 2350000) 31 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 6)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : RegularBook7045 31 9 4 :=
  ⟨6, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨223, 83, 38, 2350000, 6678⟩
  | 1 => ⟨267, 84, 38, 2350000, 17984⟩
  | 2 => ⟨284, 88, 43, 2350000, 23866⟩
  | 3 => ⟨284, 88, 43, 2350000, 33517⟩
  | _ => ⟨223, 83, 38, 2350000, 6678⟩
private def bonds : List AQInterval := [⟨0, 211, 2, 4178663, 4773049, 13234760512, 12912760131, 0⟩, ⟨1, 240, 2, 4773050, 5342798, 26432266614, 26165940588, 0⟩, ⟨2, 258, 2, 5342799, 5973998, 29621120545, 29307153205, 0⟩, ⟨3, 262, 2, 5973999, 6000000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_83_38, Koala7000.Anchor25QCert.RegularCache7045.tailRank_83_38)
  | 1 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_84_38, Koala7000.Anchor25QCert.RegularCache7045.tailRank_84_38)
  | 2 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_88_43)
  | 3 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_83_38, Koala7000.Anchor25QCert.RegularCache7045.tailRank_83_38)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_83_38.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_84_38.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_88_43.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_88_43.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (327405, 43027595, 17461470, 6612745295)
  | 1 => (414258, 63718135, 22467406, 11627995379)
  | 2 => (487784, 79655026, 27846962, 15450598174)
  | 3 => (487784, 79655026, 27846962, 15450598174)
  | _ => (327405, 43027595, 17461470, 6612745295)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_223_83_38.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_267_84_38.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_284_88_43.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_284_88_43.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_74_34, Koala7000.Anchor25QCert.RegularCache7045.tailRank_74_34)
  | 1 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_75_34, Koala7000.Anchor25QCert.RegularCache7045.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_79_39)
  | 3 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_79_39)
  | _ => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_74_34, Koala7000.Anchor25QCert.RegularCache7045.tailRank_74_34)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_74_34.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_79_39.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_79_39.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (222425, 25182815, 10556980, 3323254795)
  | 1 => (291795, 39574115, 14119630, 6361452685)
  | 2 => (350140, 50808840, 17934220, 8750553740)
  | 3 => (350140, 50808840, 17934220, 8750553740)
  | _ => (222425, 25182815, 10556980, 3323254795)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 32) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_191_74_34.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_235_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_252_79_39.symm
  | 3, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_252_79_39.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 122 2600 6000000 (383, 122, 58, 2350000) 32 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : RegularBook7045 32 9 4 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p32

namespace p33
private def book : Nat → BankSpec
  | 0 => ⟨223, 83, 38, 2350000, 12182⟩
  | 1 => ⟨274, 91, 42, 2350000, 19200⟩
  | 2 => ⟨284, 88, 43, 2350000, 28175⟩
  | _ => ⟨223, 83, 38, 2350000, 12182⟩
private def bonds : List AQInterval := [⟨0, 210, 2, 4309734, 5037421, 0, 0, 0⟩, ⟨1, 248, 2, 5037422, 5681069, 34316422293, 34002332703, 0⟩, ⟨2, 260, 2, 5681070, 6000000, 2379928633, 2075584813, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_83_38, Koala7000.Anchor25QCert.RegularCache7045.tailRank_83_38)
  | 1 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_91_42, Koala7000.Anchor25QCert.RegularCache7045.tailRank_91_42)
  | 2 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_83_38, Koala7000.Anchor25QCert.RegularCache7045.tailRank_83_38)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_83_38.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_91_42.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_88_43.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (327405, 43027595, 17461470, 6612745295)
  | 1 => (493425, 78435225, 28994427, 14722882875)
  | 2 => (487784, 79655026, 27846962, 15450598174)
  | _ => (327405, 43027595, 17461470, 6612745295)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_223_83_38.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_274_91_42.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_284_88_43.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_74_34, Koala7000.Anchor25QCert.RegularCache7045.tailRank_74_34)
  | 1 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_82_38, Koala7000.Anchor25QCert.RegularCache7045.tailRank_82_38)
  | 2 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_79_39)
  | _ => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_74_34, Koala7000.Anchor25QCert.RegularCache7045.tailRank_74_34)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_74_34.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_82_38.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_79_39.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (220990, 24908730, 10486630, 3270904560)
  | 1 => (352755, 49479300, 18661110, 8179739100)
  | 2 => (348500, 50395560, 17848120, 8646407180)
  | _ => (220990, 24908730, 10486630, 3270904560)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 33) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_190_74_34.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_241_82_38.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_251_79_39.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 122 2600 6000000 (383, 122, 58, 2350000) 33 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : RegularBook7045 33 9 4 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p33

namespace p34
private def book : Nat → BankSpec
  | 0 => ⟨223, 83, 38, 2350000, 16165⟩
  | 1 => ⟨284, 88, 43, 2350000, 21107⟩
  | 2 => ⟨284, 88, 43, 2350000, 26569⟩
  | _ => ⟨223, 83, 38, 2350000, 16165⟩
private def bonds : List AQInterval := [⟨0, 211, 2, 4440805, 5198637, 0, 0, 0⟩, ⟨1, 256, 2, 5198638, 5659465, 25503928633, 25194773053, 0⟩, ⟨2, 260, 2, 5659466, 6000000, 2379928633, 2075584813, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_83_38, Koala7000.Anchor25QCert.RegularCache7045.tailRank_83_38)
  | 1 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_88_43)
  | 2 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_83_38, Koala7000.Anchor25QCert.RegularCache7045.tailRank_83_38)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_83_38.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_88_43.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_88_43.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (327405, 43027595, 17461470, 6612745295)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | 2 => (487784, 79655026, 27846962, 15450598174)
  | _ => (327405, 43027595, 17461470, 6612745295)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_223_83_38.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_284_88_43.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_284_88_43.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_74_34, Koala7000.Anchor25QCert.RegularCache7045.tailRank_74_34)
  | 1 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_79_39)
  | 2 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_79_39)
  | _ => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_74_34, Koala7000.Anchor25QCert.RegularCache7045.tailRank_74_34)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_74_34.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_79_39.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_79_39.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (219555, 24636080, 10416280, 3219101060)
  | 1 => (346860, 49983920, 17762020, 8543085540)
  | 2 => (346860, 49983920, 17762020, 8543085540)
  | _ => (219555, 24636080, 10416280, 3219101060)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 34) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_189_74_34.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_250_79_39.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_250_79_39.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 122 2600 6000000 (383, 122, 58, 2350000) 34 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : RegularBook7045 34 9 4 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p34

namespace p35
private def book : Nat → BankSpec
  | 0 => ⟨223, 83, 38, 2350000, 16992⟩
  | 1 => ⟨274, 91, 42, 2350000, 17952⟩
  | 2 => ⟨284, 88, 43, 2350000, 30026⟩
  | _ => ⟨223, 83, 38, 2350000, 16992⟩
private def bonds : List AQInterval := [⟨0, 213, 2, 4571876, 5177043, 0, 0, 0⟩, ⟨1, 250, 2, 5177044, 5903421, 38778662813, 38288023695, 0⟩, ⟨2, 261, 2, 5903422, 6000000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_83_38, Koala7000.Anchor25QCert.RegularCache7045.tailRank_83_38)
  | 1 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_91_42, Koala7000.Anchor25QCert.RegularCache7045.tailRank_91_42)
  | 2 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_83_38, Koala7000.Anchor25QCert.RegularCache7045.tailRank_83_38)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_83_38.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_91_42.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_88_43.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (327405, 43027595, 17461470, 6612745295)
  | 1 => (493425, 78435225, 28994427, 14722882875)
  | 2 => (487784, 79655026, 27846962, 15450598174)
  | _ => (327405, 43027595, 17461470, 6612745295)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_223_83_38.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_274_91_42.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_284_88_43.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_74_34, Koala7000.Anchor25QCert.RegularCache7045.tailRank_74_34)
  | 1 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_82_38, Koala7000.Anchor25QCert.RegularCache7045.tailRank_82_38)
  | 2 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_79_39)
  | _ => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_74_34, Koala7000.Anchor25QCert.RegularCache7045.tailRank_74_34)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_74_34.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_82_38.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_79_39.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (218120, 24364865, 10345930, 3167841425)
  | 1 => (349245, 48635145, 18470270, 7976718945)
  | 2 => (345220, 49573920, 17675920, 8440585540)
  | _ => (218120, 24364865, 10345930, 3167841425)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 35) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_188_74_34.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_239_82_38.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_249_79_39.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 122 2600 6000000 (383, 122, 58, 2350000) 35 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : RegularBook7045 35 9 4 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p35

namespace p36
private def book : Nat → BankSpec
  | 0 => ⟨239, 82, 37, 2350000, 13064⟩
  | 1 => ⟨274, 91, 42, 2350000, 16625⟩
  | 2 => ⟨284, 88, 43, 2350000, 25407⟩
  | _ => ⟨239, 82, 37, 2350000, 13064⟩
private def bonds : List AQInterval := [⟨0, 222, 2, 4702947, 5063746, 0, 0, 0⟩, ⟨1, 248, 2, 5063747, 5699564, 34166022293, 33851963999, 0⟩, ⟨2, 260, 2, 5699565, 6000000, 2379928633, 2075584813, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_82_37, Koala7000.Anchor25QCert.RegularCache7045.tailRank_82_37)
  | 1 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_91_42, Koala7000.Anchor25QCert.RegularCache7045.tailRank_91_42)
  | 2 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_82_37, Koala7000.Anchor25QCert.RegularCache7045.tailRank_82_37)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_82_37.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_91_42.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_88_43.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (347852, 48440139, 18360251, 7944820379)
  | 1 => (493425, 78435225, 28994427, 14722882875)
  | 2 => (487784, 79655026, 27846962, 15450598174)
  | _ => (347852, 48440139, 18360251, 7944820379)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_239_82_37.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_274_91_42.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_284_88_43.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_73_33, Koala7000.Anchor25QCert.RegularCache7045.tailRank_73_33)
  | 1 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_82_38, Koala7000.Anchor25QCert.RegularCache7045.tailRank_82_38)
  | 2 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_79_39)
  | _ => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_73_33, Koala7000.Anchor25QCert.RegularCache7045.tailRank_73_33)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_73_33.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_82_38.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_79_39.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (233495, 27796360, 10949615, 3882373640)
  | 1 => (347490, 48215700, 18374850, 7876471590)
  | 2 => (343580, 49165560, 17589820, 8338903900)
  | _ => (233495, 27796360, 10949615, 3882373640)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 36) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_203_73_33.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_238_82_38.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_248_79_39.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 122 2600 6000000 (383, 122, 58, 2350000) 36 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : RegularBook7045 36 9 4 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p36

namespace p37
private def book : Nat → BankSpec
  | 0 => ⟨269, 87, 43, 2350000, 5472⟩
  | 1 => ⟨274, 91, 42, 2350000, 17099⟩
  | 2 => ⟨284, 88, 43, 2350000, 26842⟩
  | _ => ⟨269, 87, 43, 2350000, 5472⟩
private def bonds : List AQInterval := [⟨0, 248, 2, 4834018, 5209521, 36306906214, 35869886305, 0⟩, ⟨1, 250, 2, 5209522, 5920999, 21793272293, 21311867169, 0⟩, ⟨2, 262, 2, 5921000, 6000000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_87_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_87_43)
  | 1 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_91_42, Koala7000.Anchor25QCert.RegularCache7045.tailRank_91_42)
  | 2 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_87_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_87_43)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_87_43.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_91_42.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_88_43.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (448470, 69746820, 25283280, 12838141470)
  | 1 => (493425, 78435225, 28994427, 14722882875)
  | 2 => (487784, 79655026, 27846962, 15450598174)
  | _ => (448470, 69746820, 25283280, 12838141470)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_269_87_43.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_274_91_42.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_284_88_43.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_78_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_78_39)
  | 1 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_82_38, Koala7000.Anchor25QCert.RegularCache7045.tailRank_82_38)
  | 2 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_79_39)
  | _ => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_78_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_78_39)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_78_39.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_82_38.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_79_39.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (310400, 41846000, 15663960, 6656097200)
  | 1 => (345735, 47798010, 18279430, 7777061370)
  | 2 => (341940, 48758840, 17503720, 8238037340)
  | _ => (310400, 41846000, 15663960, 6656097200)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 37) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_232_78_39.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_237_82_38.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_247_79_39.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 122 2600 6000000 (383, 122, 58, 2350000) 37 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : RegularBook7045 37 9 4 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p37

namespace p38
private def book : Nat → BankSpec
  | 0 => ⟨274, 91, 43, 2350000, 11311⟩
  | 1 => ⟨284, 88, 43, 2350000, 20734⟩
  | _ => ⟨274, 91, 43, 2350000, 11311⟩
private def bonds : List AQInterval := [⟨0, 251, 2, 4965089, 5537246, 57299159795, 56803320132, 0⟩, ⟨1, 259, 2, 5537247, 6000000, 15995824588, 15686669497, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_91_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_91_43)
  | 1 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_91_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_91_43)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_91_43.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_88_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (494802, 78655192, 29116274, 14764067010)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | _ => (494802, 78655192, 29116274, 14764067010)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_274_91_43.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_284_88_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_82_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_82_39)
  | 1 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_79_39)
  | _ => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_82_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_82_39)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_82_39.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_79_39.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (344960, 47517800, 18262400, 7700420200)
  | 1 => (340300, 48353760, 17417620, 8137982580)
  | _ => (344960, 47517800, 18262400, 7700420200)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 38) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_236_82_39.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_246_79_39.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 122 2600 6000000 (383, 122, 58, 2350000) 38 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : RegularBook7045 38 9 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p38

namespace p39
private def book : Nat → BankSpec
  | 0 => ⟨274, 91, 42, 2350000, 15844⟩
  | 1 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨274, 91, 42, 2350000, 15844⟩
private def bonds : List AQInterval := [⟨0, 250, 2, 5096160, 5776767, 38215063766, 37725300504, 0⟩, ⟨1, 270, 2, 5776768, 6000000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_91_42, Koala7000.Anchor25QCert.RegularCache7045.tailRank_91_42)
  | 1 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_91_42, Koala7000.Anchor25QCert.RegularCache7045.tailRank_91_42)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_91_42.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_88_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (493425, 78435225, 28994427, 14722882875)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | _ => (493425, 78435225, 28994427, 14722882875)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_274_91_42.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_284_88_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_82_38, Koala7000.Anchor25QCert.RegularCache7045.tailRank_82_38)
  | 1 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_79_39)
  | _ => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_82_38, Koala7000.Anchor25QCert.RegularCache7045.tailRank_82_38)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_82_38.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_79_39.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (342225, 46967895, 18088590, 7580738295)
  | 1 => (338660, 47950320, 17331520, 8038736340)
  | _ => (342225, 46967895, 18088590, 7580738295)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 39) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_235_82_38.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_245_79_39.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 122 2600 6000000 (383, 122, 58, 2350000) 39 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : RegularBook7045 39 9 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p39

namespace p40
private def book : Nat → BankSpec
  | 0 => ⟨274, 91, 42, 2350000, 17697⟩
  | _ => ⟨274, 91, 42, 2350000, 17697⟩
private def bonds : List AQInterval := [⟨0, 251, 2, 5227231, 6000000, 23663868026, 23179978817, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_91_42, Koala7000.Anchor25QCert.RegularCache7045.tailRank_91_42)
  | _ => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_91_42, Koala7000.Anchor25QCert.RegularCache7045.tailRank_91_42)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_91_42.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (493425, 78435225, 28994427, 14722882875)
  | _ => (493425, 78435225, 28994427, 14722882875)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_274_91_42.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_82_38, Koala7000.Anchor25QCert.RegularCache7045.tailRank_82_38)
  | _ => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_82_38, Koala7000.Anchor25QCert.RegularCache7045.tailRank_82_38)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_82_38.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (340470, 46555470, 17993170, 7483818420)
  | _ => (340470, 46555470, 17993170, 7483818420)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 40) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_234_82_38.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 122 2600 6000000 (383, 122, 58, 2350000) 40 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : RegularBook7045 40 9 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p40

namespace p41
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2350000, 6229⟩
  | 1 => ⟨284, 88, 43, 2350000, 20007⟩
  | _ => ⟨284, 88, 43, 2350000, 6229⟩
private def bonds : List AQInterval := [⟨0, 264, 2, 5358302, 5698457, 26003471636, 25521007747, 0⟩, ⟨1, 260, 2, 5698458, 6000000, 2370528633, 2066186769, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_88_43)
  | 1 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.RegularCache7045.tailRank_88_43)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_88_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_284_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_284_88_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_79_39)
  | 1 => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_79_39)
  | _ => (Koala7000.Anchor25QCert.RegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.RegularCache7045.tailRank_79_39)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_79_39.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.rank_eq_79_39.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (335380, 47148360, 17159320, 7842656300)
  | 1 => (335380, 47148360, 17159320, 7842656300)
  | _ => (335380, 47148360, 17159320, 7842656300)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 41) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_243_79_39.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularCache7045.groupStats_243_79_39.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 122 2600 6000000 (383, 122, 58, 2350000) 41 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : RegularBook7045 41 9 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p41


theorem quote {m d : ℕ} (hl : 122 ≤ m) (hh : m ≤ 2600)
    (hdl : 5 ≤ d) (hdh : d ≤ 41)
    (reg : ¬(4 = 1 ∧
      (9 = 2 ∧ d ≤ 11 ∨ 9 = 3 ∧ 5 ≤ d ∧ d ≤ 11))) :
    Quote false m d 9 4 (tierBankLo d 9 4) := by
  interval_cases d
  · obtain ⟨count, book, intervals, valid, checked⟩ := p5.offer
    exact quote_book (count := count) (book := book) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p6.offer
    exact quote_book (count := count) (book := book) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p7.offer
    exact quote_book (count := count) (book := book) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p8.offer
    exact quote_book (count := count) (book := book) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p9.offer
    exact quote_book (count := count) (book := book) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p10.offer
    exact quote_book (count := count) (book := book) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p11.offer
    exact quote_book (count := count) (book := book) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p12.offer
    exact quote_book (count := count) (book := book) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p13.offer
    exact quote_book (count := count) (book := book) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p14.offer
    exact quote_book (count := count) (book := book) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p15.offer
    exact quote_book (count := count) (book := book) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p16.offer
    exact quote_book (count := count) (book := book) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p17.offer
    exact quote_book (count := count) (book := book) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p18.offer
    exact quote_book (count := count) (book := book) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p19.offer
    exact quote_book (count := count) (book := book) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p20.offer
    exact quote_book (count := count) (book := book) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p21.offer
    exact quote_book (count := count) (book := book) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p22.offer
    exact quote_book (count := count) (book := book) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p23.offer
    exact quote_book (count := count) (book := book) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p24.offer
    exact quote_book (count := count) (book := book) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p25.offer
    exact quote_book (count := count) (book := book) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p26.offer
    exact quote_book (count := count) (book := book) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p27.offer
    exact quote_book (count := count) (book := book) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p28.offer
    exact quote_book (count := count) (book := book) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p29.offer
    exact quote_book (count := count) (book := book) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p30.offer
    exact quote_book (count := count) (book := book) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p31.offer
    exact quote_book (count := count) (book := book) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p32.offer
    exact quote_book (count := count) (book := book) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p33.offer
    exact quote_book (count := count) (book := book) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p34.offer
    exact quote_book (count := count) (book := book) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p35.offer
    exact quote_book (count := count) (book := book) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p36.offer
    exact quote_book (count := count) (book := book) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p37.offer
    exact quote_book (count := count) (book := book) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p38.offer
    exact quote_book (count := count) (book := book) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p39.offer
    exact quote_book (count := count) (book := book) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p40.offer
    exact quote_book (count := count) (book := book) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p41.offer
    exact quote_book (count := count) (book := book) valid hl hh (by decide) checked


end Koala7000.Anchor25QCert.Regular7045R9H4
