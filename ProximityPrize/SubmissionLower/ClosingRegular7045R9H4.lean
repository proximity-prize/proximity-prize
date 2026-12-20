import ProximityPrize.SubmissionLower.AnchorCover7024
import ProximityPrize.SubmissionLower.MiddleClosingRegularCache7045Bundle004
import ProximityPrize.SubmissionLower.MiddleClosingRegularCache7045Bundle000
import ProximityPrize.SubmissionLower.MiddleClosingRegularCache7045Bundle001
import ProximityPrize.SubmissionLower.MiddleClosingRegularCache7045Bundle002
import ProximityPrize.SubmissionLower.MiddleClosingRegularCache7045Bundle003
import ProximityPrize.SubmissionLower.Packed7045Independent_317c0e185d455fb3_0Bundle000

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.ClosingRegular7045R9H4

namespace p5
private def book : Nat → BankSpec
  | 0 => ⟨269, 81, 38, 2350000, 1030⟩
  | 1 => ⟨269, 73, 36, 2350000, 1941⟩
  | 2 => ⟨274, 79, 36, 2350000, 2353⟩
  | _ => ⟨269, 81, 38, 2350000, 1030⟩
private def bonds : List AQInterval := [⟨0, 209, 4, 634712, 1045114, 0, 0, 0⟩, ⟨1, 218, 3, 1045115, 3008062, 43565951977, 43174260898, 0⟩, ⟨2, 218, 2, 3008063, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_81_38, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_81_38)
  | 1 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_73_36, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_73_36)
  | 2 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_79_36)
  | _ => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_81_38, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_81_38)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_81_38.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_73_36.symm
  | 2, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_79_36.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (393822, 60696922, 20670884, 11139840140)
  | 1 => (328301, 49983300, 15593243, 9139861878)
  | 2 => (383394, 59872956, 19610370, 11174625374)
  | _ => (393822, 60696922, 20670884, 11139840140)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_269_81_38.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_269_73_36.symm
  | 2, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_274_79_36.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_72_34, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_72_34)
  | 1 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_64_32, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_64_32)
  | 2 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_70_32, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_70_32)
  | _ => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_72_34, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_72_34)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_72_34.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_64_32.symm
  | 2, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_70_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (312585, 46731685, 14619815, 8388078335)
  | 1 => (253737, 37454340, 10587632, 6699541068)
  | 2 => (302445, 45831786, 13738747, 8369891244)
  | _ => (312585, 46731685, 14619815, 8388078335)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 5) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_264_72_34.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_264_64_32.symm
  | 2, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_269_70_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 3201 3439 6950000 (466, 148, 74, 2350000) 5 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : ClosingRegularBook7045 5 9 4 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p5

namespace p6
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 2350000, 1978⟩
  | 1 => ⟨300, 93, 43, 2350000, 1105⟩
  | 2 => ⟨300, 93, 43, 2350000, 1432⟩
  | 3 => ⟨300, 93, 43, 2350000, 1500⟩
  | _ => ⟨300, 93, 43, 2350000, 1978⟩
private def bonds : List AQInterval := [⟨0, 238, 4, 765783, 2031932, 92952688856, 91918890180, 0⟩, ⟨1, 250, 3, 2031933, 3150135, 129462709091, 128877865091, 0⟩, ⟨2, 248, 2, 3150136, 4268338, 0, 0, 0⟩, ⟨3, 244, 2, 4268339, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_93_43)
  | 1 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_93_43)
  | 2 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_93_43)
  | 3 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_93_43)
  | _ => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_93_43)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_93_43.symm
  | 2, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_93_43.symm
  | 3, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_93_43.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (571098, 98518706, 34375264, 20185283404)
  | 2 => (571098, 98518706, 34375264, 20185283404)
  | 3 => (571098, 98518706, 34375264, 20185283404)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_300_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_300_93_43.symm
  | 2, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_300_93_43.symm
  | 3, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_300_93_43.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_84_39, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_84_39)
  | 1 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_84_39, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_84_39)
  | 2 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_84_39, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_84_39)
  | 3 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_84_39, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_84_39)
  | _ => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_84_39, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_84_39)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_84_39.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_84_39.symm
  | 2, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_84_39.symm
  | 3, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_84_39.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (465520, 77922620, 25363020, 15598286740)
  | 1 => (465520, 77922620, 25363020, 15598286740)
  | 2 => (465520, 77922620, 25363020, 15598286740)
  | 3 => (465520, 77922620, 25363020, 15598286740)
  | _ => (465520, 77922620, 25363020, 15598286740)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 6) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_294_84_39.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_294_84_39.symm
  | 2, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_294_84_39.symm
  | 3, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_294_84_39.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 3201 3439 6950000 (466, 148, 74, 2350000) 6 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : ClosingRegularBook7045 6 9 4 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p6

namespace p7
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 2350000, 1993⟩
  | 1 => ⟨300, 93, 43, 2350000, 1128⟩
  | 2 => ⟨300, 93, 43, 2350000, 1412⟩
  | 3 => ⟨300, 93, 43, 2350000, 1500⟩
  | _ => ⟨300, 93, 43, 2350000, 1993⟩
private def bonds : List AQInterval := [⟨0, 242, 4, 896854, 2215440, 71330959474, 70199048400, 0⟩, ⟨1, 254, 3, 2215441, 3411131, 113771752414, 113070421748, 0⟩, ⟨2, 252, 2, 3411132, 4606822, 0, 0, 0⟩, ⟨3, 248, 2, 4606823, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_93_43)
  | 1 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_93_43)
  | 2 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_93_43)
  | 3 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_93_43)
  | _ => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_93_43)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_93_43.symm
  | 2, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_93_43.symm
  | 3, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_93_43.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (571098, 98518706, 34375264, 20185283404)
  | 2 => (571098, 98518706, 34375264, 20185283404)
  | 3 => (571098, 98518706, 34375264, 20185283404)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_300_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_300_93_43.symm
  | 2, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_300_93_43.symm
  | 3, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_300_93_43.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_84_39, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_84_39)
  | 1 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_84_39, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_84_39)
  | 2 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_84_39, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_84_39)
  | 3 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_84_39, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_84_39)
  | _ => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_84_39, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_84_39)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_84_39.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_84_39.symm
  | 2, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_84_39.symm
  | 3, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_84_39.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (463680, 77381660, 25260520, 15439244500)
  | 1 => (463680, 77381660, 25260520, 15439244500)
  | 2 => (463680, 77381660, 25260520, 15439244500)
  | 3 => (463680, 77381660, 25260520, 15439244500)
  | _ => (463680, 77381660, 25260520, 15439244500)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 7) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_293_84_39.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_293_84_39.symm
  | 2, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_293_84_39.symm
  | 3, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_293_84_39.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 3201 3439 6950000 (466, 148, 74, 2350000) 7 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : ClosingRegularBook7045 7 9 4 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p7

namespace p8
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 2350000, 2271⟩
  | 1 => ⟨300, 93, 43, 2350000, 1129⟩
  | 2 => ⟨300, 93, 43, 2350000, 1423⟩
  | 3 => ⟨300, 93, 43, 2350000, 1500⟩
  | _ => ⟨300, 93, 43, 2350000, 2271⟩
private def bonds : List AQInterval := [⟨0, 245, 4, 1027925, 2374198, 58271238505, 57142044965, 0⟩, ⟨1, 257, 3, 2374199, 3585916, 96475752414, 95684221318, 0⟩, ⟨2, 254, 2, 3585917, 4797633, 0, 0, 0⟩, ⟨3, 250, 2, 4797634, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_93_43)
  | 1 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_93_43)
  | 2 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_93_43)
  | 3 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_93_43)
  | _ => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_93_43)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_93_43.symm
  | 2, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_93_43.symm
  | 3, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_93_43.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (571098, 98518706, 34375264, 20185283404)
  | 2 => (571098, 98518706, 34375264, 20185283404)
  | 3 => (571098, 98518706, 34375264, 20185283404)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_300_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_300_93_43.symm
  | 2, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_300_93_43.symm
  | 3, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_300_93_43.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_84_39, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_84_39)
  | 1 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_84_39, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_84_39)
  | 2 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_84_39, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_84_39)
  | 3 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_84_39, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_84_39)
  | _ => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_84_39, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_84_39)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_84_39.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_84_39.symm
  | 2, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_84_39.symm
  | 3, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_84_39.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (461840, 76842540, 25158020, 15281282340)
  | 1 => (461840, 76842540, 25158020, 15281282340)
  | 2 => (461840, 76842540, 25158020, 15281282340)
  | 3 => (461840, 76842540, 25158020, 15281282340)
  | _ => (461840, 76842540, 25158020, 15281282340)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 8) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_292_84_39.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_292_84_39.symm
  | 2, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_292_84_39.symm
  | 3, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_292_84_39.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 3201 3439 6950000 (466, 148, 74, 2350000) 8 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : ClosingRegularBook7045 8 9 4 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p8

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 2350000, 2262⟩
  | 1 => ⟨300, 93, 43, 2350000, 1176⟩
  | 2 => ⟨300, 93, 43, 2350000, 1417⟩
  | 3 => ⟨300, 93, 43, 2350000, 1500⟩
  | _ => ⟨300, 93, 43, 2350000, 2262⟩
private def bonds : List AQInterval := [⟨0, 248, 4, 1158996, 2502313, 36646975783, 35522281930, 0⟩, ⟨1, 259, 3, 2502314, 3683495, 99765739094, 99177296054, 0⟩, ⟨2, 255, 2, 3683496, 4864676, 0, 0, 0⟩, ⟨3, 251, 2, 4864677, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_93_43)
  | 1 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_93_43)
  | 2 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_93_43)
  | 3 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_93_43)
  | _ => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_93_43)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_93_43.symm
  | 2, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_93_43.symm
  | 3, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_93_43.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (571098, 98518706, 34375264, 20185283404)
  | 2 => (571098, 98518706, 34375264, 20185283404)
  | 3 => (571098, 98518706, 34375264, 20185283404)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_300_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_300_93_43.symm
  | 2, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_300_93_43.symm
  | 3, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_300_93_43.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_84_39, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_84_39)
  | 1 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_84_39, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_84_39)
  | 2 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_84_39, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_84_39)
  | 3 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_84_39, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_84_39)
  | _ => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_84_39, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_84_39)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_84_39.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_84_39.symm
  | 2, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_84_39.symm
  | 3, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_84_39.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (460000, 76305260, 25055520, 15124396580)
  | 1 => (460000, 76305260, 25055520, 15124396580)
  | 2 => (460000, 76305260, 25055520, 15124396580)
  | 3 => (460000, 76305260, 25055520, 15124396580)
  | _ => (460000, 76305260, 25055520, 15124396580)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_291_84_39.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_291_84_39.symm
  | 2, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_291_84_39.symm
  | 3, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_291_84_39.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 3201 3439 6950000 (466, 148, 74, 2350000) 9 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : ClosingRegularBook7045 9 9 4 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 2350000, 2091⟩
  | 1 => ⟨274, 79, 36, 2350000, 2353⟩
  | _ => ⟨274, 79, 36, 2350000, 2091⟩
private def bonds : List AQInterval := [⟨0, 226, 3, 1290067, 3277994, 66125846747, 65575443088, 0⟩, ⟨1, 224, 2, 3277995, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_79_36)
  | 1 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_79_36)
  | _ => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_79_36)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_79_36.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_79_36.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | 1 => (383394, 59872956, 19610370, 11174625374)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_274_79_36.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_274_79_36.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_70_32, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_70_32)
  | 1 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_70_32, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_70_32)
  | _ => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_70_32, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_70_32)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_70_32.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (296010, 44113641, 13440482, 7911133659)
  | 1 => (296010, 44113641, 13440482, 7911133659)
  | _ => (296010, 44113641, 13440482, 7911133659)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_264_70_32.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_264_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3201 3439 6950000 (466, 148, 74, 2350000) 10 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : ClosingRegularBook7045 10 9 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 2350000, 2612⟩
  | 1 => ⟨274, 79, 36, 2350000, 2353⟩
  | _ => ⟨274, 79, 36, 2350000, 2612⟩
private def bonds : List AQInterval := [⟨0, 229, 3, 1421138, 3527342, 67274016289, 66697578331, 0⟩, ⟨1, 225, 2, 3527343, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_79_36)
  | 1 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_79_36)
  | _ => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_79_36)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_79_36.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_79_36.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | 1 => (383394, 59872956, 19610370, 11174625374)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_274_79_36.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_274_79_36.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_70_32, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_70_32)
  | 1 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_70_32, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_70_32)
  | _ => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_70_32, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_70_32)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_70_32.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (294723, 43773873, 13380829, 7821434907)
  | 1 => (294723, 43773873, 13380829, 7821434907)
  | _ => (294723, 43773873, 13380829, 7821434907)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_263_70_32.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_263_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3201 3439 6950000 (466, 148, 74, 2350000) 11 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : ClosingRegularBook7045 11 9 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 2350000, 2662⟩
  | 1 => ⟨274, 79, 36, 2350000, 2353⟩
  | _ => ⟨274, 79, 36, 2350000, 2662⟩
private def bonds : List AQInterval := [⟨0, 232, 3, 1552209, 3703227, 55355676271, 54781718342, 0⟩, ⟨1, 226, 2, 3703228, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_79_36)
  | 1 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_79_36)
  | _ => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_79_36)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_79_36.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_79_36.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | 1 => (383394, 59872956, 19610370, 11174625374)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_274_79_36.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_274_79_36.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_70_32, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_70_32)
  | 1 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_70_32, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_70_32)
  | _ => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_70_32, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_70_32)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_70_32.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (293436, 43435392, 13321176, 7732414404)
  | 1 => (293436, 43435392, 13321176, 7732414404)
  | _ => (293436, 43435392, 13321176, 7732414404)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_262_70_32.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_262_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3201 3439 6950000 (466, 148, 74, 2350000) 12 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : ClosingRegularBook7045 12 9 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 2350000, 2682⟩
  | 1 => ⟨274, 79, 36, 2350000, 2353⟩
  | _ => ⟨274, 79, 36, 2350000, 2682⟩
private def bonds : List AQInterval := [⟨0, 234, 3, 1683280, 3841477, 43258055551, 42686614956, 0⟩, ⟨1, 227, 2, 3841478, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_79_36)
  | 1 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_79_36)
  | _ => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_79_36)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_79_36.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_79_36.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | 1 => (383394, 59872956, 19610370, 11174625374)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_274_79_36.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_274_79_36.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_70_32, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_70_32)
  | 1 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_70_32, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_70_32)
  | _ => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_70_32, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_70_32)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_70_32.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (292149, 43098198, 13261523, 7644069576)
  | 1 => (292149, 43098198, 13261523, 7644069576)
  | _ => (292149, 43098198, 13261523, 7644069576)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_261_70_32.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_261_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3201 3439 6950000 (466, 148, 74, 2350000) 13 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : ClosingRegularBook7045 13 9 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 2350000, 2589⟩
  | 1 => ⟨274, 79, 36, 2350000, 2353⟩
  | _ => ⟨274, 79, 36, 2350000, 2589⟩
private def bonds : List AQInterval := [⟨0, 236, 3, 1814351, 3958123, 30516291918, 29967321853, 0⟩, ⟨1, 227, 2, 3958124, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_79_36)
  | 1 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_79_36)
  | _ => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_79_36)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_79_36.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_79_36.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | 1 => (383394, 59872956, 19610370, 11174625374)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_274_79_36.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_274_79_36.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_70_32, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_70_32)
  | 1 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_70_32, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_70_32)
  | _ => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_70_32, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_70_32)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_70_32.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (290862, 42762291, 13201870, 7556397849)
  | 1 => (290862, 42762291, 13201870, 7556397849)
  | _ => (290862, 42762291, 13201870, 7556397849)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_260_70_32.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_260_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3201 3439 6950000 (466, 148, 74, 2350000) 14 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : ClosingRegularBook7045 14 9 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 2350000, 2645⟩
  | 1 => ⟨274, 79, 36, 2350000, 2353⟩
  | _ => ⟨274, 79, 36, 2350000, 2645⟩
private def bonds : List AQInterval := [⟨0, 238, 3, 1945422, 4056566, 19061229165, 18494823569, 0⟩, ⟨1, 228, 2, 4056567, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_79_36)
  | 1 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_79_36)
  | _ => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_79_36)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_79_36.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_79_36.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | 1 => (383394, 59872956, 19610370, 11174625374)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_274_79_36.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_274_79_36.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_70_32, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_70_32)
  | 1 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_70_32, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_70_32)
  | _ => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_70_32, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_70_32)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_70_32.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (289575, 42427671, 13142217, 7469396649)
  | 1 => (289575, 42427671, 13142217, 7469396649)
  | _ => (289575, 42427671, 13142217, 7469396649)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_259_70_32.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_259_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3201 3439 6950000 (466, 148, 74, 2350000) 15 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : ClosingRegularBook7045 15 9 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 2350000, 2558⟩
  | 1 => ⟨274, 79, 36, 2350000, 2353⟩
  | _ => ⟨274, 79, 36, 2350000, 2558⟩
private def bonds : List AQInterval := [⟨0, 239, 3, 2076493, 4063589, 6967815742, 6403926606, 0⟩, ⟨1, 229, 2, 4063590, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_79_36)
  | 1 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_79_36)
  | _ => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_79_36)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_79_36.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_79_36.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | 1 => (383394, 59872956, 19610370, 11174625374)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_274_79_36.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_274_79_36.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_70_32, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_70_32)
  | 1 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_70_32, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_70_32)
  | _ => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_70_32, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_70_32)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_70_32.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (288288, 42094338, 13082564, 7383063402)
  | 1 => (288288, 42094338, 13082564, 7383063402)
  | _ => (288288, 42094338, 13082564, 7383063402)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_258_70_32.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_258_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3201 3439 6950000 (466, 148, 74, 2350000) 16 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : ClosingRegularBook7045 16 9 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨269, 81, 38, 2350000, 1944⟩
  | 1 => ⟨269, 77, 38, 2350000, 1091⟩
  | 2 => ⟨274, 79, 36, 2350000, 1383⟩
  | 3 => ⟨274, 79, 36, 2350000, 2353⟩
  | _ => ⟨269, 81, 38, 2350000, 1944⟩
private def bonds : List AQInterval := [⟨0, 231, 3, 2207564, 3415463, 7855712988, 7276341211, 0⟩, ⟨1, 232, 2, 3415464, 5157712, 72616866401, 72355641465, 0⟩, ⟨2, 255, 2, 5157713, 6899961, 0, 0, 0⟩, ⟨3, 255, 2, 6899962, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_81_38, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_81_38)
  | 1 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_77_38, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_77_38)
  | 2 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_79_36)
  | 3 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_79_36)
  | _ => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_81_38, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_81_38)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_81_38.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_77_38.symm
  | 2, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_79_36.symm
  | 3, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_79_36.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (393822, 60696922, 20670884, 11139840140)
  | 1 => (361140, 55322540, 18072860, 10134431840)
  | 2 => (383394, 59872956, 19610370, 11174625374)
  | 3 => (383394, 59872956, 19610370, 11174625374)
  | _ => (393822, 60696922, 20670884, 11139840140)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_269_81_38.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_269_77_38.symm
  | 2, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_274_79_36.symm
  | 3, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_274_79_36.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_72_34, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_72_34)
  | 1 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_68_34, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_68_34)
  | 2 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_70_32, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_70_32)
  | 3 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_70_32, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_70_32)
  | _ => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_72_34, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_72_34)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_72_34.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_68_34.symm
  | 2, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_70_32.symm
  | 3, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_70_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (296205, 42497455, 13837355, 7293334685)
  | 1 => (268275, 38238375, 11868465, 6549789575)
  | 2 => (287001, 41762292, 13022911, 7297395534)
  | 3 => (287001, 41762292, 13022911, 7297395534)
  | _ => (296205, 42497455, 13837355, 7293334685)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_252_72_34.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_252_68_34.symm
  | 2, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_257_70_32.symm
  | 3, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_257_70_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 3201 3439 6950000 (466, 148, 74, 2350000) 17 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : ClosingRegularBook7045 17 9 4 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨267, 84, 38, 2350000, 2459⟩
  | 1 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨267, 84, 38, 2350000, 2459⟩
private def bonds : List AQInterval := [⟨0, 238, 3, 2338635, 4240138, 15792191048, 15181188184, 0⟩, ⟨1, 247, 2, 4240139, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_84_38, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_84_38)
  | 1 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_84_38, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_84_38)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_84_38.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_88_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (414258, 63718135, 22467406, 11627995379)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | _ => (414258, 63718135, 22467406, 11627995379)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_267_84_38.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_284_88_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_75_34, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_75_34)
  | 1 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_79_39)
  | _ => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_75_34, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_75_34)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_79_39.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (312375, 44564765, 15141280, 7572019735)
  | 1 => (373100, 56766960, 19139620, 10297058980)
  | _ => (312375, 44564765, 15141280, 7572019735)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_249_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_266_79_39.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3201 3439 6950000 (466, 148, 74, 2350000) 18 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : ClosingRegularBook7045 18 9 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2350000, 1847⟩
  | 1 => ⟨255, 80, 36, 2350000, 1384⟩
  | 2 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨284, 88, 43, 2350000, 1847⟩
private def bonds : List AQInterval := [⟨0, 249, 3, 2469706, 3789903, 50937598575, 50251088029, 0⟩, ⟨1, 230, 2, 3789904, 6321414, 60803409095, 60550704164, 0⟩, ⟨2, 256, 2, 6321415, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_88_43)
  | 1 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_80_36, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_80_36)
  | 2 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_88_43)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_80_36.symm
  | 2, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_88_43.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (359640, 52811580, 18566304, 9204077820)
  | 2 => (487784, 79655026, 27846962, 15450598174)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_284_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_255_80_36.symm
  | 2, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_284_88_43.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_79_39)
  | 1 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_71_32)
  | 2 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_79_39)
  | _ => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_79_39)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_79_39.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_79_39.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (371460, 56330720, 19053520, 10181019140)
  | 1 => (265980, 35959000, 12196624, 5791077820)
  | 2 => (371460, 56330720, 19053520, 10181019140)
  | _ => (371460, 56330720, 19053520, 10181019140)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_265_79_39.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_236_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_265_79_39.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 3201 3439 6950000 (466, 148, 74, 2350000) 19 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : ClosingRegularBook7045 19 9 4 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2350000, 1899⟩
  | 1 => ⟨255, 80, 36, 2350000, 1403⟩
  | 2 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨284, 88, 43, 2350000, 1899⟩
private def bonds : List AQInterval := [⟨0, 250, 3, 2600777, 3964107, 33115210550, 32476079619, 0⟩, ⟨1, 233, 2, 3964108, 6584266, 53123605830, 52829773988, 0⟩, ⟨2, 259, 2, 6584267, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_88_43)
  | 1 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_80_36, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_80_36)
  | 2 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_88_43)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_80_36.symm
  | 2, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_88_43.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (359640, 52811580, 18566304, 9204077820)
  | 2 => (487784, 79655026, 27846962, 15450598174)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_284_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_255_80_36.symm
  | 2, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_284_88_43.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_79_39)
  | 1 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_71_32)
  | 2 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_79_39)
  | _ => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_79_39)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_79_39.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_79_39.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (369820, 55896120, 18967420, 10065850140)
  | 1 => (264660, 35647480, 12134628, 5717559100)
  | 2 => (369820, 55896120, 18967420, 10065850140)
  | _ => (369820, 55896120, 18967420, 10065850140)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_264_79_39.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_235_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_264_79_39.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 3201 3439 6950000 (466, 148, 74, 2350000) 20 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : ClosingRegularBook7045 20 9 4 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2350000, 1891⟩
  | 1 => ⟨255, 80, 36, 2350000, 1495⟩
  | 2 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨284, 88, 43, 2350000, 1891⟩
private def bonds : List AQInterval := [⟨0, 252, 3, 2731848, 4103007, 16498366556, 15792889443, 0⟩, ⟨1, 235, 2, 4103008, 6764991, 56387749330, 56131188145, 0⟩, ⟨2, 261, 2, 6764992, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_88_43)
  | 1 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_80_36, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_80_36)
  | 2 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_88_43)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_80_36.symm
  | 2, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_88_43.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (359640, 52811580, 18566304, 9204077820)
  | 2 => (487784, 79655026, 27846962, 15450598174)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_284_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_255_80_36.symm
  | 2, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_284_88_43.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_79_39)
  | 1 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_71_32)
  | 2 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_79_39)
  | _ => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_79_39)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_79_39.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_79_39.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (368180, 55463160, 18881320, 9951548700)
  | 1 => (263340, 35337280, 12072632, 5644662100)
  | 2 => (368180, 55463160, 18881320, 9951548700)
  | _ => (368180, 55463160, 18881320, 9951548700)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_263_79_39.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_234_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_263_79_39.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 3201 3439 6950000 (466, 148, 74, 2350000) 21 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : ClosingRegularBook7045 21 9 4 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2350000, 1789⟩
  | 1 => ⟨255, 80, 36, 2350000, 1425⟩
  | 2 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨284, 88, 43, 2350000, 1789⟩
private def bonds : List AQInterval := [⟨0, 254, 3, 2862919, 4143038, 741517290, 25783559, 0⟩, ⟨1, 235, 2, 4143039, 6738654, 43803505830, 43508030583, 0⟩, ⟨2, 261, 2, 6738655, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_88_43)
  | 1 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_80_36, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_80_36)
  | 2 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_88_43)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_80_36.symm
  | 2, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_88_43.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (359640, 52811580, 18566304, 9204077820)
  | 2 => (487784, 79655026, 27846962, 15450598174)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_284_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_255_80_36.symm
  | 2, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_284_88_43.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_79_39)
  | 1 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_71_32)
  | 2 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_79_39)
  | _ => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_79_39)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_79_39.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_79_39.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (366540, 55031840, 18795220, 9838111540)
  | 1 => (262020, 35028400, 12010636, 5572384180)
  | 2 => (366540, 55031840, 18795220, 9838111540)
  | _ => (366540, 55031840, 18795220, 9838111540)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_262_79_39.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_233_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_262_79_39.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 3201 3439 6950000 (466, 148, 74, 2350000) 22 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : ClosingRegularBook7045 22 9 4 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 2350000, 1735⟩
  | 1 => ⟨269, 87, 43, 2350000, 1329⟩
  | 2 => ⟨300, 93, 43, 2350000, 1500⟩
  | _ => ⟨300, 93, 43, 2350000, 1735⟩
private def bonds : List AQInterval := [⟨0, 268, 3, 2993990, 4240162, 47269089094, 46553206149, 0⟩, ⟨1, 244, 2, 4240163, 6558415, 90707040655, 90281644932, 0⟩, ⟨2, 270, 2, 6558416, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_93_43)
  | 1 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_87_43, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_87_43)
  | 2 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_93_43)
  | _ => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_93_43)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_87_43.symm
  | 2, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_93_43.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (448470, 69746820, 25283280, 12838141470)
  | 2 => (571098, 98518706, 34375264, 20185283404)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_300_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_269_87_43.symm
  | 2, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_300_93_43.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_84_39, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_84_39)
  | 1 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_78_39, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_78_39)
  | 2 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_84_39, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_84_39)
  | _ => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_84_39, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_84_39)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_84_39.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_78_39.symm
  | 2, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_84_39.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (434240, 68976540, 23620520, 13038957140)
  | 1 => (332800, 47210800, 16825120, 7941330800)
  | 2 => (434240, 68976540, 23620520, 13038957140)
  | _ => (434240, 68976540, 23620520, 13038957140)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_277_84_39.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_246_78_39.symm
  | 2, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_277_84_39.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 3201 3439 6950000 (466, 148, 74, 2350000) 23 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : ClosingRegularBook7045 23 9 4 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 2350000, 1775⟩
  | 1 => ⟨269, 87, 43, 2350000, 1371⟩
  | 2 => ⟨300, 93, 43, 2350000, 1500⟩
  | _ => ⟨300, 93, 43, 2350000, 1775⟩
private def bonds : List AQInterval := [⟨0, 270, 3, 3125061, 4417163, 28471445748, 27676541602, 0⟩, ⟨1, 247, 2, 4417164, 6855090, 81560836791, 81244005867, 0⟩, ⟨2, 273, 2, 6855091, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_93_43)
  | 1 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_87_43, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_87_43)
  | 2 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_93_43)
  | _ => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_93_43)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_87_43.symm
  | 2, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_93_43.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (448470, 69746820, 25283280, 12838141470)
  | 2 => (571098, 98518706, 34375264, 20185283404)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_300_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_269_87_43.symm
  | 2, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_300_93_43.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_84_39, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_84_39)
  | 1 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_78_39, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_78_39)
  | 2 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_84_39, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_84_39)
  | _ => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_84_39, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_84_39)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_84_39.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_78_39.symm
  | 2, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_84_39.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (432400, 68466860, 23518020, 12897775780)
  | 1 => (331200, 46817200, 16742180, 7844505200)
  | 2 => (432400, 68466860, 23518020, 12897775780)
  | _ => (432400, 68466860, 23518020, 12897775780)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_276_84_39.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_245_78_39.symm
  | 2, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_276_84_39.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 3201 3439 6950000 (466, 148, 74, 2350000) 24 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : ClosingRegularBook7045 24 9 4 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 2350000, 1770⟩
  | 1 => ⟨284, 88, 43, 2350000, 1325⟩
  | _ => ⟨300, 93, 43, 2350000, 1770⟩
private def bonds : List AQInterval := [⟨0, 272, 3, 3256132, 4551991, 9671452414, 8865614658, 0⟩, ⟨1, 259, 2, 4551992, 6950000, 94901734374, 94545556964, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_93_43)
  | 1 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_93_43)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_88_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_300_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_284_88_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_84_39, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_84_39)
  | 1 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_79_39)
  | _ => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_84_39, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_84_39)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_84_39.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_79_39.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (430560, 67959020, 23415520, 12757611940)
  | 1 => (361620, 53747720, 18536920, 9502952940)
  | _ => (430560, 67959020, 23415520, 12757611940)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_275_84_39.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_259_79_39.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3201 3439 6950000 (466, 148, 74, 2350000) 25 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : ClosingRegularBook7045 25 9 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p25

namespace p26
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 2350000, 1868⟩
  | 1 => ⟨274, 91, 43, 2350000, 1327⟩
  | _ => ⟨300, 93, 43, 2350000, 1868⟩
private def bonds : List AQInterval := [⟨0, 274, 3, 3387203, 4563163, 3250322523, 2411845057, 0⟩, ⟨1, 252, 2, 4563164, 6950000, 95707778147, 95248301099, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_93_43)
  | 1 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_91_43, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_91_43)
  | _ => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_93_43)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_91_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (494802, 78655192, 29116274, 14764067010)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_300_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_274_91_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_84_39, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_84_39)
  | 1 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_82_39, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_82_39)
  | _ => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_84_39, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_84_39)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_84_39.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_82_39.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (428720, 67453020, 23313020, 12618461940)
  | 1 => (366080, 52639400, 19412240, 8942659880)
  | _ => (428720, 67453020, 23313020, 12618461940)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 26) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_274_84_39.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_248_82_39.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3201 3439 6950000 (466, 148, 74, 2350000) 26 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : ClosingRegularBook7045 26 9 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p26

namespace p27
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 2350000, 1785⟩
  | 1 => ⟨305, 100, 47, 2350000, 1500⟩
  | _ => ⟨305, 100, 47, 2350000, 1785⟩
private def bonds : List AQInterval := [⟨0, 281, 3, 3518274, 4872283, 40630155892, 39667775427, 0⟩, ⟨1, 264, 2, 4872284, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_100_47)
  | 1 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_100_47)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_100_47.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_305_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_305_100_47.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_91_43, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_91_43)
  | 1 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_91_43, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_91_43)
  | _ => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_91_43, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_91_43)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_91_43.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_91_43.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (503426, 81039728, 29637322, 15423401994)
  | 1 => (503426, 81039728, 29637322, 15423401994)
  | _ => (503426, 81039728, 29637322, 15423401994)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 27) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_278_91_43.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_278_91_43.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3201 3439 6950000 (466, 148, 74, 2350000) 27 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : ClosingRegularBook7045 27 9 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p27

namespace p28
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 2350000, 1777⟩
  | 1 => ⟨305, 100, 47, 2350000, 1500⟩
  | _ => ⟨305, 100, 47, 2350000, 1777⟩
private def bonds : List AQInterval := [⟨0, 284, 3, 3649345, 5035853, 20363755892, 19420163831, 0⟩, ⟨1, 265, 2, 5035854, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_100_47)
  | 1 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_100_47)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_100_47.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_305_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_305_100_47.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_91_43, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_91_43)
  | 1 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_91_43, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_91_43)
  | _ => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_91_43, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_91_43)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_91_43.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_91_43.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (501270, 80440360, 29507060, 15256777690)
  | 1 => (501270, 80440360, 29507060, 15256777690)
  | _ => (501270, 80440360, 29507060, 15256777690)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 28) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_277_91_43.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_277_91_43.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3201 3439 6950000 (466, 148, 74, 2350000) 28 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : ClosingRegularBook7045 28 9 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p28

namespace p29
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 2350000, 1788⟩
  | 1 => ⟨305, 100, 47, 2350000, 1500⟩
  | _ => ⟨305, 100, 47, 2350000, 1788⟩
private def bonds : List AQInterval := [⟨0, 285, 3, 3780416, 5108216, 0, 0, 0⟩, ⟨1, 265, 2, 5108217, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_100_47)
  | 1 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_100_47)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_100_47.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_305_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_305_100_47.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_91_43, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_91_43)
  | 1 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_91_43, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_91_43)
  | _ => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_91_43, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_91_43)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_91_43.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_91_43.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (499114, 79843148, 29376798, 15091349966)
  | 1 => (499114, 79843148, 29376798, 15091349966)
  | _ => (499114, 79843148, 29376798, 15091349966)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 29) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_276_91_43.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_276_91_43.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3201 3439 6950000 (466, 148, 74, 2350000) 29 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : ClosingRegularBook7045 29 9 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p29

namespace p30
private def book : Nat → BankSpec
  | 0 => ⟨309, 101, 48, 2350000, 1630⟩
  | 1 => ⟨289, 100, 48, 2350000, 1144⟩
  | _ => ⟨309, 101, 48, 2350000, 1630⟩
private def bonds : List AQInterval := [⟨0, 287, 3, 3911487, 4851966, 4827881375, 3865410386, 0⟩, ⟨1, 265, 2, 4851967, 6950000, 136165217623, 135560181225, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_101_48, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_101_48)
  | 1 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_100_48, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_100_48)
  | _ => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_101_48, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_101_48)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_101_48.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_100_48.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (686637, 122837022, 44896299, 25979821560)
  | 1 => (623280, 105082411, 40291622, 20842890929)
  | _ => (686637, 122837022, 44896299, 25979821560)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_309_101_48.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_289_100_48.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_92_44, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_92_44)
  | 1 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_91_44, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_91_44)
  | _ => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_92_44, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_92_44)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_92_44.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_91_44.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (515970, 83438670, 30720930, 15942173520)
  | 1 => (463320, 70151040, 27239130, 12481155000)
  | _ => (515970, 83438670, 30720930, 15942173520)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 30) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_279_92_44.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_259_91_44.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3201 3439 6950000 (466, 148, 74, 2350000) 30 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : ClosingRegularBook7045 30 9 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p30

namespace p31
private def book : Nat → BankSpec
  | 0 => ⟨309, 101, 48, 2350000, 783⟩
  | 1 => ⟨217, 80, 36, 2350000, 2000⟩
  | 2 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨309, 101, 48, 2350000, 783⟩
private def bonds : List AQInterval := [⟨0, 291, 3, 4042558, 4287376, 0, 0, 0⟩, ⟨1, 208, 2, 4287377, 6746072, 1975947241, 1778586841, 0⟩, ⟨2, 261, 2, 6746073, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_101_48, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_101_48)
  | 1 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_80_36, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_80_36)
  | 2 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_101_48, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_101_48)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_101_48.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_80_36.symm
  | 2, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_88_43.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (686637, 122837022, 44896299, 25979821560)
  | 1 => (296370, 37848225, 15217212, 5657636145)
  | 2 => (487784, 79655026, 27846962, 15450598174)
  | _ => (686637, 122837022, 44896299, 25979821560)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_309_101_48.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_217_80_36.symm
  | 2, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_284_88_43.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_92_44, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_92_44)
  | 1 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_71_32)
  | 2 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_79_39)
  | _ => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_92_44, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_92_44)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_92_44.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_79_39.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (513765, 82823475, 30586170, 15770534115)
  | 1 => (199980, 22000000, 9096824, 2825004820)
  | 2 => (351780, 51223760, 18020320, 8855528500)
  | _ => (513765, 82823475, 30586170, 15770534115)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 31) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_278_92_44.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_186_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_253_79_39.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 3201 3439 6950000 (466, 148, 74, 2350000) 31 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : ClosingRegularBook7045 31 9 4 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨456, 142, 71, 2350000, 1632⟩
  | 1 => ⟨217, 80, 36, 2350000, 1791⟩
  | 2 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨456, 142, 71, 2350000, 1632⟩
private def bonds : List AQInterval := [⟨0, 428, 4, 4173629, 5336885, 247675138276, 244035300765, 0⟩, ⟨1, 212, 2, 5336886, 6500141, 0, 0, 0⟩, ⟨2, 258, 2, 6500142, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_142_71, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_142_71)
  | 1 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_80_36, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_80_36)
  | 2 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_142_71, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_142_71)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_142_71.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_80_36.symm
  | 2, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_88_43.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (2001024, 525030768, 184623288, 163465105968)
  | 1 => (296370, 37848225, 15217212, 5657636145)
  | 2 => (487784, 79655026, 27846962, 15450598174)
  | _ => (2001024, 525030768, 184623288, 163465105968)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_456_142_71.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_217_80_36.symm
  | 2, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_284_88_43.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_133_67, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_133_67)
  | 1 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_71_32)
  | 2 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_79_39)
  | _ => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_133_67, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_133_67)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_133_67.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_79_39.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1633326, 398843630, 141090208, 115505365828)
  | 1 => (198660, 21754480, 9034828, 2779338100)
  | 2 => (350140, 50808840, 17934220, 8750553740)
  | _ => (1633326, 398843630, 141090208, 115505365828)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 32) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_424_133_67.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_185_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_252_79_39.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 3201 3439 6950000 (466, 148, 74, 2350000) 32 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : ClosingRegularBook7045 32 9 4 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p32

namespace p33
private def book : Nat → BankSpec
  | 0 => ⟨223, 83, 38, 2350000, 2056⟩
  | 1 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨223, 83, 38, 2350000, 2056⟩
private def bonds : List AQInterval := [⟨0, 213, 2, 4304700, 6942609, 3118010512, 2881136980, 0⟩, ⟨1, 263, 2, 6942610, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_83_38, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_83_38)
  | 1 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_83_38, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_83_38)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_83_38.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_88_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (327405, 43027595, 17461470, 6612745295)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | _ => (327405, 43027595, 17461470, 6612745295)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_223_83_38.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_284_88_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_74_34, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_74_34)
  | 1 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_79_39)
  | _ => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_74_34, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_74_34)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_74_34.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_79_39.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (220990, 24908730, 10486630, 3270904560)
  | 1 => (348500, 50395560, 17848120, 8646407180)
  | _ => (220990, 24908730, 10486630, 3270904560)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 33) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_190_74_34.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_251_79_39.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3201 3439 6950000 (466, 148, 74, 2350000) 33 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : ClosingRegularBook7045 33 9 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p33

namespace p34
private def book : Nat → BankSpec
  | 0 => ⟨223, 83, 38, 2350000, 2306⟩
  | _ => ⟨223, 83, 38, 2350000, 2306⟩
private def bonds : List AQInterval := [⟨0, 218, 2, 4435771, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_83_38, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_83_38)
  | _ => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_83_38, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_83_38)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_83_38.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (327405, 43027595, 17461470, 6612745295)
  | _ => (327405, 43027595, 17461470, 6612745295)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_223_83_38.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_74_34, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_74_34)
  | _ => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_74_34, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_74_34)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_74_34.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (219555, 24636080, 10416280, 3219101060)
  | _ => (219555, 24636080, 10416280, 3219101060)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 34) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_189_74_34.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 3201 3439 6950000 (466, 148, 74, 2350000) 34 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : ClosingRegularBook7045 34 9 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p34

namespace p35
private def book : Nat → BankSpec
  | 0 => ⟨223, 83, 38, 2350000, 2061⟩
  | 1 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨223, 83, 38, 2350000, 2061⟩
private def bonds : List AQInterval := [⟨0, 216, 2, 4566842, 6628388, 0, 0, 0⟩, ⟨1, 260, 2, 6628389, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_83_38, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_83_38)
  | 1 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_83_38, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_83_38)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_83_38.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_88_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (327405, 43027595, 17461470, 6612745295)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | _ => (327405, 43027595, 17461470, 6612745295)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_223_83_38.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_284_88_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_74_34, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_74_34)
  | 1 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_79_39)
  | _ => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_74_34, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_74_34)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_74_34.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_79_39.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (218120, 24364865, 10345930, 3167841425)
  | 1 => (345220, 49573920, 17675920, 8440585540)
  | _ => (218120, 24364865, 10345930, 3167841425)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 35) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_188_74_34.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_249_79_39.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3201 3439 6950000 (466, 148, 74, 2350000) 35 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : ClosingRegularBook7045 35 9 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p35

namespace p36
private def book : Nat → BankSpec
  | 0 => ⟨239, 82, 37, 2350000, 668⟩
  | 1 => ⟨274, 91, 43, 2350000, 1333⟩
  | 2 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨239, 82, 37, 2350000, 668⟩
private def bonds : List AQInterval := [⟨0, 222, 2, 4697913, 4965336, 0, 0, 0⟩, ⟨1, 253, 2, 4965337, 6730994, 62224990759, 61889673679, 0⟩, ⟨2, 261, 2, 6730995, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_82_37, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_82_37)
  | 1 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_91_43, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_91_43)
  | 2 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_82_37, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_82_37)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_82_37.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_91_43.symm
  | 2, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_88_43.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (347852, 48440139, 18360251, 7944820379)
  | 1 => (494802, 78655192, 29116274, 14764067010)
  | 2 => (487784, 79655026, 27846962, 15450598174)
  | _ => (347852, 48440139, 18360251, 7944820379)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_239_82_37.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_274_91_43.symm
  | 2, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_284_88_43.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_73_33, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_73_33)
  | 1 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_82_39, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_82_39)
  | 2 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_79_39)
  | _ => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_73_33, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_73_33)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_73_33.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_82_39.symm
  | 2, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_79_39.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (233495, 27796360, 10949615, 3882373640)
  | 1 => (348480, 48353800, 18454040, 7898971080)
  | 2 => (343580, 49165560, 17589820, 8338903900)
  | _ => (233495, 27796360, 10949615, 3882373640)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 36) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_203_73_33.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_238_82_39.symm
  | 2, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_248_79_39.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 3201 3439 6950000 (466, 148, 74, 2350000) 36 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : ClosingRegularBook7045 36 9 4 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p36

namespace p37
private def book : Nat → BankSpec
  | 0 => ⟨239, 82, 37, 2350000, 575⟩
  | 1 => ⟨269, 87, 43, 2350000, 1090⟩
  | 2 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨239, 82, 37, 2350000, 575⟩
private def bonds : List AQInterval := [⟨0, 224, 2, 4828984, 4896234, 0, 0, 0⟩, ⟨1, 245, 2, 4896235, 5981945, 30568217973, 30210981950, 0⟩, ⟨2, 258, 2, 5981946, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_82_37, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_82_37)
  | 1 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_87_43, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_87_43)
  | 2 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_82_37, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_82_37)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_82_37.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_87_43.symm
  | 2, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_88_43.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (347852, 48440139, 18360251, 7944820379)
  | 1 => (448470, 69746820, 25283280, 12838141470)
  | 2 => (487784, 79655026, 27846962, 15450598174)
  | _ => (347852, 48440139, 18360251, 7944820379)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_239_82_37.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_269_87_43.symm
  | 2, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_284_88_43.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_73_33, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_73_33)
  | 1 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_78_39, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_78_39)
  | 2 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_79_39)
  | _ => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_73_33, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_73_33)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_73_33.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_78_39.symm
  | 2, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_79_39.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (232101, 27513378, 10882278, 3824928294)
  | 1 => (310400, 41846000, 15663960, 6656097200)
  | 2 => (341940, 48758840, 17503720, 8238037340)
  | _ => (232101, 27513378, 10882278, 3824928294)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 37) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_202_73_33.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_232_78_39.symm
  | 2, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_247_79_39.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 3201 3439 6950000 (466, 148, 74, 2350000) 37 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : ClosingRegularBook7045 37 9 4 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p37

namespace p38
private def book : Nat → BankSpec
  | 0 => ⟨274, 91, 42, 2350000, 981⟩
  | 1 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨274, 91, 42, 2350000, 981⟩
private def bonds : List AQInterval := [⟨0, 253, 2, 4960055, 6115906, 61277942595, 60943720386, 0⟩, ⟨1, 259, 2, 6115907, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_91_42, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_91_42)
  | 1 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_91_42, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_91_42)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_91_42.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_88_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (493425, 78435225, 28994427, 14722882875)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | _ => (493425, 78435225, 28994427, 14722882875)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_274_91_42.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_284_88_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_82_38, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_82_38)
  | 1 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_79_39)
  | _ => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_82_38, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_82_38)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_82_38.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_79_39.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (343980, 47382075, 18184010, 7678484775)
  | 1 => (340300, 48353760, 17417620, 8137982580)
  | _ => (343980, 47382075, 18184010, 7678484775)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 38) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_236_82_38.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_246_79_39.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3201 3439 6950000 (466, 148, 74, 2350000) 38 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : ClosingRegularBook7045 38 9 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p38

namespace p39
private def book : Nat → BankSpec
  | 0 => ⟨274, 91, 42, 2350000, 1200⟩
  | 1 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨274, 91, 42, 2350000, 1200⟩
private def bonds : List AQInterval := [⟨0, 253, 2, 5091126, 6487341, 44672851035, 44234239890, 0⟩, ⟨1, 260, 2, 6487342, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_91_42, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_91_42)
  | 1 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_91_42, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_91_42)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_91_42.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_88_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (493425, 78435225, 28994427, 14722882875)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | _ => (493425, 78435225, 28994427, 14722882875)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_274_91_42.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_284_88_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_82_38, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_82_38)
  | 1 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_79_39)
  | _ => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_82_38, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_82_38)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_82_38.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_79_39.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (342225, 46967895, 18088590, 7580738295)
  | 1 => (338660, 47950320, 17331520, 8038736340)
  | _ => (342225, 46967895, 18088590, 7580738295)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 39) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_235_82_38.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_245_79_39.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3201 3439 6950000 (466, 148, 74, 2350000) 39 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : ClosingRegularBook7045 39 9 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p39

namespace p40
private def book : Nat → BankSpec
  | 0 => ⟨274, 91, 42, 2350000, 1251⟩
  | 1 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨274, 91, 42, 2350000, 1251⟩
private def bonds : List AQInterval := [⟨0, 255, 2, 5222197, 6732760, 32300101035, 31896358778, 0⟩, ⟨1, 261, 2, 6732761, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_91_42, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_91_42)
  | 1 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_91_42, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_91_42)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_91_42.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_88_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (493425, 78435225, 28994427, 14722882875)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | _ => (493425, 78435225, 28994427, 14722882875)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_274_91_42.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_284_88_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_82_38, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_82_38)
  | 1 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_79_39)
  | _ => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_82_38, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_82_38)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_82_38.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_79_39.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (340470, 46555470, 17993170, 7483818420)
  | 1 => (337020, 47548520, 17245420, 7940295340)
  | _ => (340470, 46555470, 17993170, 7483818420)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 40) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_234_82_38.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_244_79_39.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3201 3439 6950000 (466, 148, 74, 2350000) 40 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : ClosingRegularBook7045 40 9 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p40

namespace p41
private def book : Nat → BankSpec
  | 0 => ⟨274, 91, 42, 2350000, 1398⟩
  | 1 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨274, 91, 42, 2350000, 1398⟩
private def bonds : List AQInterval := [⟨0, 257, 2, 5353268, 6933786, 36127701716, 35637614224, 0⟩, ⟨1, 263, 2, 6933787, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_91_42, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_91_42)
  | 1 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_91_42, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_91_42)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_91_42.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_88_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (493425, 78435225, 28994427, 14722882875)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | _ => (493425, 78435225, 28994427, 14722882875)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_274_91_42.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_284_88_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_82_38, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_82_38)
  | 1 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_79_39)
  | _ => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_82_38, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_82_38)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_82_38.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_79_39.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (338715, 46144800, 17897750, 7387721640)
  | 1 => (335380, 47148360, 17159320, 7842656300)
  | _ => (338715, 46144800, 17897750, 7387721640)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 41) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_233_82_38.symm
  | 1, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_243_79_39.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3201 3439 6950000 (466, 148, 74, 2350000) 41 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : ClosingRegularBook7045 41 9 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p41

namespace p42
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2350000, 1389⟩
  | _ => ⟨284, 88, 43, 2350000, 1389⟩
private def bonds : List AQInterval := [⟨0, 264, 2, 5484339, 6950000, 25872854410, 25503746364, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_88_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_88_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_284_88_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_79_39)
  | _ => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_79_39)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_79_39.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (333740, 46749840, 17073220, 7745815940)
  | _ => (333740, 46749840, 17073220, 7745815940)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 42) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_242_79_39.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 3201 3439 6950000 (466, 148, 74, 2350000) 42 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : ClosingRegularBook7045 42 9 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p42

namespace p43
private def book : Nat → BankSpec
  | 0 => ⟨289, 100, 48, 2350000, 1124⟩
  | _ => ⟨289, 100, 48, 2350000, 1124⟩
private def bonds : List AQInterval := [⟨0, 269, 2, 5615410, 6950000, 59825487838, 59220875485, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_100_48, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_100_48)
  | _ => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_100_48, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_100_48)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_100_48.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (623280, 105082411, 40291622, 20842890929)
  | _ => (623280, 105082411, 40291622, 20842890929)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_289_100_48.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_91_44, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_91_44)
  | _ => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_91_44, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_91_44)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_91_44.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (435240, 63046800, 25541070, 10683389160)
  | _ => (435240, 63046800, 25541070, 10683389160)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 43) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_246_91_44.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 3201 3439 6950000 (466, 148, 74, 2350000) 43 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : ClosingRegularBook7045 43 9 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p43

namespace p44
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 2350000, 1005⟩
  | _ => ⟨305, 100, 47, 2350000, 1005⟩
private def bonds : List AQInterval := [⟨0, 282, 2, 5746481, 6950000, 78855731950, 78359566703, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_91_43, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_91_43)
  | _ => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_91_43, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_91_43)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_91_43.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (466774, 71143688, 27422868, 12750591546)
  | _ => (466774, 71143688, 27422868, 12750591546)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 44) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_261_91_43.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 3201 3439 6950000 (466, 148, 74, 2350000) 44 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : ClosingRegularBook7045 44 9 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p44

namespace p45
private def book : Nat → BankSpec
  | 0 => ⟨191, 71, 32, 2350000, 630⟩
  | _ => ⟨191, 71, 32, 2350000, 630⟩
private def bonds : List AQInterval := [⟨0, 165, 1, 5877552, 6950000, 28068271450, 27999569884, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_71_32)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_71_32.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (206580, 23247400, 9406804, 3060776620)
  | _ => (206580, 23247400, 9406804, 3060776620)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_191_71_32.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_62_28, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_62_28)
  | _ => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_62_28, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_62_28)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_62_28.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (117740, 10332700, 4652760, 1048860400)
  | _ => (117740, 10332700, 4652760, 1048860400)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 45) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_146_62_28.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 3201 3439 6950000 (466, 148, 74, 2350000) 45 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : ClosingRegularBook7045 45 9 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p45

namespace p46
private def book : Nat → BankSpec
  | 0 => ⟨191, 71, 32, 2350000, 777⟩
  | _ => ⟨191, 71, 32, 2350000, 777⟩
private def bonds : List AQInterval := [⟨0, 163, 1, 6008623, 6950000, 18710575332, 18645719262, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_71_32)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_71_32.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (206580, 23247400, 9406804, 3060776620)
  | _ => (206580, 23247400, 9406804, 3060776620)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_191_71_32.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_62_28, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_62_28)
  | _ => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_62_28, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_62_28)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_62_28.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (116725, 10184510, 4611145, 1027224660)
  | _ => (116725, 10184510, 4611145, 1027224660)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 46) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_145_62_28.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 3201 3439 6950000 (466, 148, 74, 2350000) 46 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : ClosingRegularBook7045 46 9 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p46

namespace p47
private def book : Nat → BankSpec
  | 0 => ⟨191, 71, 32, 2350000, 818⟩
  | _ => ⟨191, 71, 32, 2350000, 818⟩
private def bonds : List AQInterval := [⟨0, 163, 1, 6139694, 6950000, 12518326634, 12455395757, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_71_32)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_71_32.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (206580, 23247400, 9406804, 3060776620)
  | _ => (206580, 23247400, 9406804, 3060776620)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_191_71_32.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_62_28, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_62_28)
  | _ => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_62_28, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_62_28)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_62_28.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (115710, 10037335, 4569530, 1005884285)
  | _ => (115710, 10037335, 4569530, 1005884285)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 47) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_144_62_28.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 3201 3439 6950000 (466, 148, 74, 2350000) 47 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : ClosingRegularBook7045 47 9 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p47

namespace p48
private def book : Nat → BankSpec
  | 0 => ⟨191, 71, 32, 2350000, 2262⟩
  | _ => ⟨191, 71, 32, 2350000, 2262⟩
private def bonds : List AQInterval := [⟨0, 163, 1, 6270765, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_71_32)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_71_32.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (206580, 23247400, 9406804, 3060776620)
  | _ => (206580, 23247400, 9406804, 3060776620)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_191_71_32.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_62_28, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_62_28)
  | _ => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_62_28, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_62_28)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_62_28.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (114695, 9891175, 4527915, 984837245)
  | _ => (114695, 9891175, 4527915, 984837245)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 48) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_143_62_28.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 3201 3439 6950000 (466, 148, 74, 2350000) 48 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : ClosingRegularBook7045 48 9 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p48

namespace p49
private def book : Nat → BankSpec
  | 0 => ⟨191, 71, 32, 2350000, 901⟩
  | _ => ⟨191, 71, 32, 2350000, 901⟩
private def bonds : List AQInterval := [⟨0, 163, 1, 6401836, 6950000, 6250877939, 6189889370, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_71_32)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_71_32.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (206580, 23247400, 9406804, 3060776620)
  | _ => (206580, 23247400, 9406804, 3060776620)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_191_71_32.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_62_28, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_62_28)
  | _ => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_62_28, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_62_28)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_62_28.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (113680, 9746030, 4486300, 964081510)
  | _ => (113680, 9746030, 4486300, 964081510)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 49) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_142_62_28.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 3201 3439 6950000 (466, 148, 74, 2350000) 49 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : ClosingRegularBook7045 49 9 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p49

namespace p50
private def book : Nat → BankSpec
  | 0 => ⟨191, 71, 32, 2350000, 2262⟩
  | _ => ⟨191, 71, 32, 2350000, 2262⟩
private def bonds : List AQInterval := [⟨0, 163, 1, 6532907, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_71_32)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_71_32.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (206580, 23247400, 9406804, 3060776620)
  | _ => (206580, 23247400, 9406804, 3060776620)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_191_71_32.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_62_28, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_62_28)
  | _ => (Koala7000.Anchor25QCert.ClosingRegularCache7045.baseRank_62_28, Koala7000.Anchor25QCert.ClosingRegularCache7045.tailRank_62_28)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_62_28.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (112665, 9601900, 4444685, 943615050)
  | _ => (112665, 9601900, 4444685, 943615050)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 50) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_141_62_28.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 3201 3439 6950000 (466, 148, 74, 2350000) 50 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : ClosingRegularBook7045 50 9 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p50

theorem quote {m d : ℕ} (hl : 3201 ≤ m) (hh : m ≤ 3439)
    (hdl : 5 ≤ d) (hdh : d ≤ 50)
    (reg : ¬(4 = 1 ∧
      (9 = 2 ∧ d ≤ 11 ∨ 9 = 3 ∧ 5 ≤ d ∧ d ≤ 11)))
    (skipPatch : ¬(9 = 4 ∧ ((4 = 1 ∧ 11 ≤ d ∧ d ≤ 12) ∨ (4 = 2 ∧ 10 ≤ d ∧ d ≤ 12)))) :
    Quote true m d 9 4 (tierBankHi d 9 4) := by
  interval_cases d
  · obtain ⟨count, book, intervals, valid, checked⟩ := p5.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p6.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p7.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p8.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p9.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p10.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p11.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p12.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p13.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p14.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p15.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p16.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p17.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p18.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p19.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p20.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p21.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p22.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p23.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p24.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p25.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p26.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p27.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p28.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p29.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p30.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p31.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p32.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p33.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p34.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p35.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p36.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p37.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p38.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p39.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p40.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p41.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p42.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p43.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p44.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p45.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p46.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p47.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p48.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p49.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p50.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked

end Koala7000.Anchor25QCert.ClosingRegular7045R9H4
