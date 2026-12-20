import ProximityPrize.SubmissionLower.UpperRegular7045Bundle003
import ProximityPrize.SubmissionLower.AnchorCover7024
import ProximityPrize.SubmissionLower.MiddleUpperRegularCache7045Bundle000
import ProximityPrize.SubmissionLower.MiddleUpperRegularCache7045Bundle001
import ProximityPrize.SubmissionLower.MiddleUpperRegularCache7045Bundle002
import ProximityPrize.SubmissionLower.MiddleUpperRegularCache7045Bundle003
import ProximityPrize.SubmissionLower.Packed7045Independent_317c0e185d455fb3_0Bundle000

section BundlePiece0

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.UpperRegular7045R8H2

namespace p6
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 2350000, 2353⟩
  | _ => ⟨274, 79, 36, 2350000, 2353⟩
private def bonds : List AQInterval := [⟨0, 229, 4, 770418, 2651856, 18457450625, 17574342360, 0⟩, ⟨0, 213, 2, 2651857, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_36.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_79_36.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_34, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_34)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_34, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_34)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_71_34.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (310555, 46978925, 14341355, 8552121445)
  | _ => (310555, 46978925, 14341355, 8552121445)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 6) (b.w - 8) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_268_71_34.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 6 8 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 6 8 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p6

namespace p7
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 2350000, 2353⟩
  | _ => ⟨274, 79, 36, 2350000, 2353⟩
private def bonds : List AQInterval := [⟨0, 232, 4, 901489, 2766115, 5015528795, 4273115551, 0⟩, ⟨0, 214, 2, 2766116, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_36.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_79_36.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_34, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_34)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_34, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_34)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_71_34.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (309225, 46622485, 14278670, 8456595525)
  | _ => (309225, 46622485, 14278670, 8456595525)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 7) (b.w - 8) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_267_71_34.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 7 8 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 7 8 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p7

namespace p8
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 2350000, 2353⟩
  | _ => ⟨274, 79, 36, 2350000, 2353⟩
private def bonds : List AQInterval := [⟨0, 237, 4, 1032560, 2842111, 2440352858, 1534100174, 0⟩, ⟨0, 216, 2, 2842112, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_36.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_79_36.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_34, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_34)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_34, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_34)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_71_34.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (307895, 46267375, 14215985, 8361781155)
  | _ => (307895, 46267375, 14215985, 8361781155)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 8) (b.w - 8) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_266_71_34.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 8 8 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 8 8 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p8

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 2350000, 2353⟩
  | _ => ⟨274, 79, 36, 2350000, 2353⟩
private def bonds : List AQInterval := [⟨0, 238, 4, 1163631, 2708880, 0, 0, 0⟩, ⟨0, 217, 2, 2708881, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_36.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_79_36.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_34, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_34)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_34, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_34)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_71_34.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (306565, 45913595, 14153300, 8267675675)
  | _ => (306565, 45913595, 14153300, 8267675675)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 8) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_265_71_34.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 9 8 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 9 8 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 2350000, 2353⟩
  | _ => ⟨274, 79, 36, 2350000, 2353⟩
private def bonds : List AQInterval := [⟨0, 233, 4, 1294702, 1943883, 0, 0, 0⟩, ⟨0, 229, 3, 1943884, 4095792, 47666524375, 46895887594, 0⟩, ⟨0, 223, 2, 4095793, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_36.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_79_36.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_34, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_34)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_34, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_34)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_71_34.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (305235, 45561145, 14090615, 8174276425)
  | _ => (305235, 45561145, 14090615, 8174276425)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 8) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_264_71_34.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 10 8 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 10 8 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨284, 88, 43, 2350000, 1572⟩
private def bonds : List AQInterval := [⟨0, 248, 4, 1425773, 2621575, 17978520836, 16720850725, 0⟩, ⟨0, 227, 2, 2621576, 4845959, 206567264202, 205824126627, 0⟩, ⟨0, 240, 2, 4845960, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_80_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_80_41)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_80_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_80_41)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_80_41.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (393354, 61324561, 20444240, 11410374169)
  | _ => (393354, 61324561, 20444240, 11410374169)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 8) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_273_80_41.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 11 8 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 11 8 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨284, 88, 43, 2350000, 1572⟩
private def bonds : List AQInterval := [⟨0, 252, 4, 1556844, 2742151, 4843272286, 3883283122, 0⟩, ⟨0, 227, 2, 2742152, 4897406, 183880660036, 183338145398, 0⟩, ⟨0, 240, 2, 4897407, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_80_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_80_41)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_80_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_80_41)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_80_41.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (391673, 60865648, 20354860, 11285090920)
  | _ => (391673, 60865648, 20354860, 11285090920)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 8) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_272_80_41.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 12 8 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 12 8 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 2350000, 1500⟩
  | _ => ⟨300, 93, 43, 2350000, 1500⟩
private def bonds : List AQInterval := [⟨0, 262, 4, 1687915, 2617426, 73049977961, 70662942698, 0⟩, ⟨0, 259, 3, 2617427, 4084467, 100059133090, 98352865544, 0⟩, ⟨0, 247, 2, 4084468, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_93_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_300_93_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_85_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_85_41)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_85_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_85_41)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_85_41.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (463995, 76144950, 25605517, 14899348170)
  | _ => (463995, 76144950, 25605517, 14899348170)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 8) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_287_85_41.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 13 8 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 13 8 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 2350000, 1500⟩
  | _ => ⟨300, 93, 43, 2350000, 1500⟩
private def bonds : List AQInterval := [⟨0, 267, 4, 1818986, 2871902, 45174418817, 43190980917, 0⟩, ⟨0, 265, 3, 2871903, 4516234, 56833851196, 55848602669, 0⟩, ⟨0, 248, 2, 4516235, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_93_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_300_93_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_85_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_85_41)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_85_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_85_41)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_85_41.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (462105, 75602520, 25498788, 14743670760)
  | _ => (462105, 75602520, 25498788, 14743670760)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 8) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_286_85_41.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 14 8 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 14 8 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 2350000, 1500⟩
  | _ => ⟨300, 93, 43, 2350000, 1500⟩
private def bonds : List AQInterval := [⟨0, 270, 4, 1950057, 3031720, 19054207757, 17593628765, 0⟩, ⟨0, 269, 3, 3031721, 4736893, 44854344016, 43916733046, 0⟩, ⟨0, 250, 2, 4736894, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_93_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_300_93_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_85_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_85_41)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_85_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_85_41)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_85_41.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (460215, 75061980, 25392059, 14589076320)
  | _ => (460215, 75061980, 25392059, 14589076320)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 8) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_285_85_41.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 15 8 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 15 8 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 2350000, 1500⟩
  | _ => ⟨300, 93, 43, 2350000, 1500⟩
private def bonds : List AQInterval := [⟨0, 274, 4, 2081128, 3161028, 3222773854, 2088124378, 0⟩, ⟨0, 272, 3, 3161029, 4882227, 37970045438, 36920998869, 0⟩, ⟨0, 251, 2, 4882228, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_93_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_300_93_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_85_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_85_41)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_85_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_85_41)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_85_41.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (458325, 74523330, 25285330, 14435561070)
  | _ => (458325, 74523330, 25285330, 14435561070)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 8) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_85_41.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 16 8 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 16 8 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 2350000, 1500⟩
  | _ => ⟨300, 93, 43, 2350000, 1500⟩
private def bonds : List AQInterval := [⟨0, 274, 4, 2212199, 2995686, 0, 0, 0⟩, ⟨0, 267, 3, 2995687, 4495726, 64537853221, 63476676504, 0⟩, ⟨0, 252, 2, 4495727, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_93_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_300_93_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_85_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_85_41)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_85_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_85_41)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_85_41.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (456435, 73986570, 25178601, 14283121230)
  | _ => (456435, 73986570, 25178601, 14283121230)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 8) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_283_85_41.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 17 8 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 17 8 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 2350000, 1500⟩
  | _ => ⟨305, 100, 47, 2350000, 1500⟩
private def bonds : List AQInterval := [⟨0, 281, 4, 2343270, 3281746, 30860109937, 29063628469, 0⟩, ⟨0, 276, 3, 3281747, 4920515, 63653059844, 62482964815, 0⟩, ⟨0, 255, 2, 4920516, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_92_45, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_92_45)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_92_45, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_92_45)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_92_45.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (534336, 88560488, 31865074, 17383701944)
  | _ => (534336, 88560488, 31865074, 17383701944)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 8) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_287_92_45.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 18 8 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 18 8 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 2350000, 1500⟩
  | _ => ⟨305, 100, 47, 2350000, 1500⟩
private def bonds : List AQInterval := [⟨0, 285, 4, 2474341, 3456169, 4705961263, 3370906891, 0⟩, ⟨0, 280, 3, 3456170, 5165658, 39558698622, 38491503584, 0⟩, ⟨0, 258, 2, 5165659, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_92_45, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_92_45)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_92_45, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_92_45)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_92_45.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (532128, 87926792, 31730041, 17201831192)
  | _ => (532128, 87926792, 31730041, 17201831192)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 8) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_286_92_45.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 19 8 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 19 8 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 2350000, 1500⟩
  | 1 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨305, 100, 47, 2350000, 1500⟩
private def bonds : List AQInterval := [⟨0, 284, 4, 2605412, 2902926, 0, 0, 0⟩, ⟨1, 254, 3, 2902927, 4121597, 49053889070, 47779817018, 0⟩, ⟨1, 249, 2, 4121598, 6950000, 70014196168, 69552322494, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_100_47)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_100_47)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_305_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_92_45, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_92_45)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_80_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_80_41)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_92_45, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_92_45)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_92_45.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_80_41.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (529920, 87295304, 31595008, 17021225624)
  | 1 => (378225, 57254860, 19639820, 10315523740)
  | _ => (529920, 87295304, 31595008, 17021225624)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 8) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_285_92_45.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_264_80_41.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 20 8 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 20 8 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨269, 81, 40, 2350000, 2350⟩
  | 1 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨269, 81, 40, 2350000, 2350⟩
private def bonds : List AQInterval := [⟨0, 244, 3, 2736483, 4325615, 17302841594, 16463116591, 0⟩, ⟨1, 246, 2, 4325616, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_81_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_81_40)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_81_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_81_40)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_81_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (395199, 60910010, 20780809, 11178859510)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | _ => (395199, 60910010, 20780809, 11178859510)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_269_81_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_73_38, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_73_38)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_80_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_80_41)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_73_38, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_73_38)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_73_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_80_41.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (298775, 42336066, 14161232, 7158145652)
  | 1 => (376544, 56811076, 19550440, 10198364764)
  | _ => (298775, 42336066, 14161232, 7158145652)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 8) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_248_73_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_263_80_41.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 21 8 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 21 8 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨355, 103, 47, 2350000, 2458⟩
  | 1 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨355, 103, 47, 2350000, 2458⟩
private def bonds : List AQInterval := [⟨0, 327, 4, 2867554, 4344602, 36901438847, 34715249617, 0⟩, ⟨1, 247, 2, 4344603, 6950000, 7962266540, 7536818778, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_103_47, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_103_47)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_103_47, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_103_47)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_103_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (833112, 168697200, 55607664, 40788904968)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | _ => (833112, 168697200, 55607664, 40788904968)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_355_103_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_95_45, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_95_45)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_80_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_80_41)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_95_45, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_95_45)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_95_45.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_80_41.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (672129, 127411651, 41481650, 28881859759)
  | 1 => (374863, 56368973, 19461060, 10082091675)
  | _ => (672129, 127411651, 41481650, 28881859759)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 8) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_333_95_45.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_262_80_41.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 22 8 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 22 8 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨355, 103, 47, 2350000, 2458⟩
  | 1 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨355, 103, 47, 2350000, 2458⟩
private def bonds : List AQInterval := [⟨0, 330, 4, 2998625, 4468322, 11221708432, 9566502593, 0⟩, ⟨1, 247, 2, 4468323, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_103_47, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_103_47)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_103_47, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_103_47)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_103_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (833112, 168697200, 55607664, 40788904968)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | _ => (833112, 168697200, 55607664, 40788904968)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_355_103_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_95_45, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_95_45)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_80_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_80_41)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_95_45, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_95_45)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_95_45.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_80_41.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (669783, 126630433, 41333645, 28621714165)
  | 1 => (373182, 55928551, 19371680, 9966701111)
  | _ => (669783, 126630433, 41333645, 28621714165)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 8) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_332_95_45.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_261_80_41.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 23 8 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 23 8 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨269, 87, 43, 2350000, 2142⟩
  | 1 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨269, 87, 43, 2350000, 2142⟩
private def bonds : List AQInterval := [⟨0, 251, 3, 3129696, 4802972, 12165829747, 11477626214, 0⟩, ⟨1, 248, 2, 4802973, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_87_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_87_43)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_87_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_87_43)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_87_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (448470, 69746820, 25283280, 12838141470)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | _ => (448470, 69746820, 25283280, 12838141470)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_269_87_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_41)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_80_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_80_41)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_41)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_80_41.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (338660, 47950320, 17331520, 8038736340)
  | 1 => (371501, 55489810, 19282300, 9852189710)
  | _ => (338660, 47950320, 17331520, 8038736340)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 8) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_245_79_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_260_80_41.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 24 8 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 24 8 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨267, 84, 38, 2350000, 2351⟩
  | 1 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨267, 84, 38, 2350000, 2351⟩
private def bonds : List AQInterval := [⟨0, 252, 3, 3260767, 4808437, 0, 0, 0⟩, ⟨1, 248, 2, 4808438, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_84_38, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_84_38)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_84_38, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_84_38)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_84_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (414258, 63718135, 22467406, 11627995379)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | _ => (414258, 63718135, 22467406, 11627995379)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_267_84_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_76_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_76_36)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_80_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_80_41)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_76_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_76_36)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_76_36.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_80_41.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (310985, 43345241, 15300462, 7169926045)
  | 1 => (369820, 55052750, 19192920, 9738554110)
  | _ => (310985, 43345241, 15300462, 7169926045)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 8) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_242_76_36.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_259_80_41.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 25 8 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 25 8 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p25

namespace p26
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2350000, 1937⟩
  | 1 => ⟨259, 90, 44, 2350000, 1384⟩
  | _ => ⟨284, 88, 43, 2350000, 1937⟩
private def bonds : List AQInterval := [⟨0, 263, 3, 3391838, 4542033, 21162265909, 20442282924, 0⟩, ⟨1, 241, 2, 4542034, 6950000, 97390435795, 96928722169, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_90_44, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_90_44)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_90_44.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (454725, 68745255, 26456985, 12224374995)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_259_90_44.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_80_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_80_41)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_82_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_82_42)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_80_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_80_41)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_80_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_82_42.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (368139, 54617371, 19103540, 9625790949)
  | 1 => (340452, 46382763, 18037663, 7425714555)
  | _ => (368139, 54617371, 19103540, 9625790949)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 26) (b.w - 8) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_258_80_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_233_82_42.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 26 8 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 26 8 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p26

namespace p27
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2350000, 1801⟩
  | 1 => ⟨269, 87, 43, 2350000, 1434⟩
  | _ => ⟨284, 88, 43, 2350000, 1801⟩
private def bonds : List AQInterval := [⟨0, 265, 3, 3522909, 4586711, 4697907658, 3981350661, 0⟩, ⟨1, 248, 2, 4586712, 6950000, 99615890655, 99253147188, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_87_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_87_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_87_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (448470, 69746820, 25283280, 12838141470)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_269_87_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_80_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_80_41)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_41)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_80_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_80_41)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_80_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_41.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (366458, 54183673, 19014160, 9513896865)
  | 1 => (333740, 46749840, 17073220, 7745815940)
  | _ => (366458, 54183673, 19014160, 9513896865)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 27) (b.w - 8) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_257_80_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_242_79_41.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 27 8 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 27 8 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p27

namespace p28
private def book : Nat → BankSpec
  | 0 => ⟨274, 91, 43, 2350000, 1715⟩
  | 1 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨274, 91, 43, 2350000, 1715⟩
private def bonds : List AQInterval := [⟨0, 267, 3, 3653980, 4869546, 0, 0, 0⟩, ⟨1, 250, 2, 4869547, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_43)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_43)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_91_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (494802, 78655192, 29116274, 14764067010)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | _ => (494802, 78655192, 29116274, 14764067010)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_91_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_83_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_83_41)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_80_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_80_41)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_83_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_83_41)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_83_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_80_41.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (371133, 53078641, 19930715, 8952889519)
  | 1 => (364777, 53751656, 18924780, 9402868496)
  | _ => (371133, 53078641, 19930715, 8952889519)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 28) (b.w - 8) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_246_83_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_256_80_41.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 28 8 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 28 8 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p28

namespace p29
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 2350000, 1478⟩
  | 1 => ⟨300, 93, 43, 2350000, 1500⟩
  | _ => ⟨300, 93, 43, 2350000, 1478⟩
private def bonds : List AQInterval := [⟨0, 281, 3, 3785051, 4880347, 20761102414, 19967906134, 0⟩, ⟨1, 262, 2, 4880348, 6950000, 32583993613, 32040747612, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_93_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (571098, 98518706, 34375264, 20185283404)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_300_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_300_93_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_85_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_85_41)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_85_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_85_41)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_85_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_85_41)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_85_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_85_41.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (433755, 67692870, 23897853, 12536349210)
  | 1 => (433755, 67692870, 23897853, 12536349210)
  | _ => (433755, 67692870, 23897853, 12536349210)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 29) (b.w - 8) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_271_85_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_271_85_41.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 29 8 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 29 8 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p29

namespace p30
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 2350000, 1811⟩
  | 1 => ⟨300, 93, 43, 2350000, 1500⟩
  | _ => ⟨300, 93, 43, 2350000, 1811⟩
private def bonds : List AQInterval := [⟨0, 282, 3, 3916122, 5062045, 22446045748, 21663425084, 0⟩, ⟨1, 261, 2, 5062046, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_93_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (571098, 98518706, 34375264, 20185283404)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_300_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_300_93_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_85_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_85_41)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_85_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_85_41)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_85_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_85_41)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_85_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_85_41.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (431865, 67180680, 23791124, 12397545720)
  | 1 => (431865, 67180680, 23791124, 12397545720)
  | _ => (431865, 67180680, 23791124, 12397545720)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 30) (b.w - 8) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_270_85_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_270_85_41.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 30 8 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 30 8 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p30

namespace p31
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 2350000, 1750⟩
  | 1 => ⟨300, 93, 43, 2350000, 1500⟩
  | _ => ⟨300, 93, 43, 2350000, 1750⟩
private def bonds : List AQInterval := [⟨0, 284, 3, 4047193, 5153809, 2804752414, 1995990543, 0⟩, ⟨1, 262, 2, 5153810, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_93_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (571098, 98518706, 34375264, 20185283404)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_300_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_300_93_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_85_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_85_41)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_85_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_85_41)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_85_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_85_41)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_85_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_85_41.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (429975, 66670380, 23684395, 12259764720)
  | 1 => (429975, 66670380, 23684395, 12259764720)
  | _ => (429975, 66670380, 23684395, 12259764720)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 31) (b.w - 8) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_269_85_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_269_85_41.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 31 8 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 31 8 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 2350000, 963⟩
  | 1 => ⟨210, 71, 31, 2350000, 881⟩
  | _ => ⟨210, 71, 31, 2350000, 963⟩
private def bonds : List AQInterval := [⟨0, 199, 2, 4178264, 5123063, 0, 0, 0⟩, ⟨1, 209, 2, 5123064, 5487708, 0, 0, 0⟩, ⟨1, 170, 1, 5487709, 6950000, 40209047855, 40087282969, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_31, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_31)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_31, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_31)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_31, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_31)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_71_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_71_31.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (230256, 28116160, 10490000, 4050029200)
  | 1 => (230256, 28116160, 10490000, 4050029200)
  | _ => (230256, 28116160, 10490000, 4050029200)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_210_71_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_210_71_31.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_63_29, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_63_29)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_63_29, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_63_29)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_63_29, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_63_29)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_63_29.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_63_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (154875, 16130275, 6275475, 1974395675)
  | 1 => (154875, 16130275, 6275475, 1974395675)
  | _ => (154875, 16130275, 6275475, 1974395675)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 32) (b.w - 8) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_178_63_29.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_178_63_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 32 8 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 32 8 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p32

namespace p33
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 2350000, 1500⟩
  | _ => ⟨305, 100, 47, 2350000, 1500⟩
private def bonds : List AQInterval := [⟨0, 302, 3, 4309335, 5749538, 0, 0, 0⟩, ⟨0, 265, 2, 5749539, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_92_45, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_92_45)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_92_45, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_92_45)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_92_45.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (501216, 79286888, 29839579, 14786475704)
  | _ => (501216, 79286888, 29839579, 14786475704)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 33) (b.w - 8) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_272_92_45.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 33 8 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 33 8 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p33

namespace p34
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 2350000, 1500⟩
  | _ => ⟨305, 100, 47, 2350000, 1500⟩
private def bonds : List AQInterval := [⟨0, 306, 3, 4440406, 5800062, 0, 0, 0⟩, ⟨0, 266, 2, 5800063, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_92_45, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_92_45)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_92_45, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_92_45)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_92_45.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (499008, 78686312, 29704546, 14623119032)
  | _ => (499008, 78686312, 29704546, 14623119032)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 34) (b.w - 8) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_271_92_45.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 34 8 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 34 8 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p34

namespace p35
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 2350000, 1882⟩
  | 1 => ⟨305, 100, 47, 2350000, 1500⟩
  | _ => ⟨305, 100, 47, 2350000, 1882⟩
private def bonds : List AQInterval := [⟨0, 296, 3, 4571477, 5538737, 0, 0, 0⟩, ⟨1, 266, 2, 5538738, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_100_47)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_100_47)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_100_47.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_305_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_305_100_47.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_92_45, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_92_45)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_92_45, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_92_45)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_92_45, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_92_45)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_92_45.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_92_45.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (496800, 78087944, 29569513, 14460961304)
  | 1 => (496800, 78087944, 29569513, 14460961304)
  | _ => (496800, 78087944, 29569513, 14460961304)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 35) (b.w - 8) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_270_92_45.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_270_92_45.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 35 8 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 35 8 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p35

namespace p36
private def book : Nat → BankSpec
  | 0 => ⟨217, 80, 36, 2350000, 2297⟩
  | _ => ⟨217, 80, 36, 2350000, 2297⟩
private def bonds : List AQInterval := [⟨0, 210, 2, 4702548, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_80_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_80_36)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_80_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_80_36)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_80_36.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (296370, 37848225, 15217212, 5657636145)
  | _ => (296370, 37848225, 15217212, 5657636145)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_217_80_36.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_72_34, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_72_34)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_72_34, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_72_34)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_72_34.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (199290, 21466900, 9207800, 2688999950)
  | _ => (199290, 21466900, 9207800, 2688999950)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 36) (b.w - 8) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_181_72_34.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 36 8 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 36 8 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p36

namespace p37
private def book : Nat → BankSpec
  | 0 => ⟨217, 80, 36, 2350000, 2297⟩
  | _ => ⟨217, 80, 36, 2350000, 2297⟩
private def bonds : List AQInterval := [⟨0, 213, 2, 4833619, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_80_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_80_36)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_80_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_80_36)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_80_36.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (296370, 37848225, 15217212, 5657636145)
  | _ => (296370, 37848225, 15217212, 5657636145)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_217_80_36.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_72_34, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_72_34)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_72_34, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_72_34)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_72_34.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (197925, 21219835, 9142595, 2644281185)
  | _ => (197925, 21219835, 9142595, 2644281185)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 37) (b.w - 8) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_180_72_34.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 37 8 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 37 8 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p37

namespace p38
private def book : Nat → BankSpec
  | 0 => ⟨223, 83, 38, 2350000, 1506⟩
  | 1 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨223, 83, 38, 2350000, 1506⟩
private def bonds : List AQInterval := [⟨0, 211, 2, 4964690, 6023653, 0, 0, 0⟩, ⟨1, 255, 2, 6023654, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_83_38, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_83_38)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_83_38, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_83_38)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_83_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (327405, 43027595, 17461470, 6612745295)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | _ => (327405, 43027595, 17461470, 6612745295)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_223_83_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_75_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_75_36)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_80_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_80_41)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_75_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_75_36)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_75_36.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_80_41.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (219780, 24267560, 10579114, 3110450140)
  | 1 => (347967, 49523941, 18030980, 8339459491)
  | _ => (219780, 24267560, 10579114, 3110450140)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 38) (b.w - 8) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_185_75_36.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_246_80_41.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 38 8 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 38 8 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p38

namespace p39
private def book : Nat → BankSpec
  | 0 => ⟨223, 83, 38, 2350000, 2306⟩
  | _ => ⟨223, 83, 38, 2350000, 2306⟩
private def bonds : List AQInterval := [⟨0, 217, 2, 5095761, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_83_38, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_83_38)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_83_38, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_83_38)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_83_38.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (327405, 43027595, 17461470, 6612745295)
  | _ => (327405, 43027595, 17461470, 6612745295)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_223_83_38.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_75_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_75_36)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_75_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_75_36)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_75_36.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (218300, 23993760, 10505410, 3059797140)
  | _ => (218300, 23993760, 10505410, 3059797140)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 39) (b.w - 8) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_184_75_36.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 39 8 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 39 8 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p39

namespace p40
private def book : Nat → BankSpec
  | 0 => ⟨274, 91, 42, 2350000, 1074⟩
  | 1 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨274, 91, 42, 2350000, 1074⟩
private def bonds : List AQInterval := [⟨0, 253, 2, 5226832, 6422982, 64238959514, 63820854424, 0⟩, ⟨1, 257, 2, 6422983, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_42)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_42)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_91_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (493425, 78435225, 28994427, 14722882875)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | _ => (493425, 78435225, 28994427, 14722882875)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_91_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_83_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_83_40)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_80_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_80_41)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_83_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_83_40)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_83_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_80_41.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (349074, 47813216, 18703216, 7690566554)
  | 1 => (344605, 48698570, 17852220, 8136830070)
  | _ => (349074, 47813216, 18703216, 7690566554)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 40) (b.w - 8) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_234_83_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_244_80_41.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 40 8 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 40 8 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p40

namespace p41
private def book : Nat → BankSpec
  | 0 => ⟨274, 91, 42, 2350000, 1263⟩
  | 1 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨274, 91, 42, 2350000, 1263⟩
private def bonds : List AQInterval := [⟨0, 256, 2, 5357903, 6782060, 71176146810, 70787790730, 0⟩, ⟨1, 261, 2, 6782061, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_42)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_42)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_91_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (493425, 78435225, 28994427, 14722882875)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | _ => (493425, 78435225, 28994427, 14722882875)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_91_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_83_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_83_40)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_80_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_80_41)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_83_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_83_40)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_83_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_80_41.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (347270, 47391080, 18603750, 7591786730)
  | 1 => (342924, 48288406, 17762840, 8036750054)
  | _ => (347270, 47391080, 18603750, 7591786730)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 41) (b.w - 8) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_233_83_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_243_80_41.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 41 8 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 41 8 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p41

namespace p42
private def book : Nat → BankSpec
  | 0 => ⟨274, 91, 42, 2350000, 1305⟩
  | _ => ⟨274, 91, 42, 2350000, 1305⟩
private def bonds : List AQInterval := [⟨0, 257, 2, 5488974, 6950000, 56070351035, 55741339610, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_42)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_42)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_91_42.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (493425, 78435225, 28994427, 14722882875)
  | _ => (493425, 78435225, 28994427, 14722882875)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_91_42.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_83_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_83_40)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_83_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_83_40)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_83_40.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (345466, 46970748, 18504284, 7493849374)
  | _ => (345466, 46970748, 18504284, 7493849374)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 42) (b.w - 8) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_232_83_40.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 42 8 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 42 8 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p42

namespace p43
private def book : Nat → BankSpec
  | 0 => ⟨274, 91, 42, 2350000, 965⟩
  | _ => ⟨274, 91, 42, 2350000, 965⟩
private def bonds : List AQInterval := [⟨0, 260, 2, 5620045, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_42)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_42)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_91_42.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (493425, 78435225, 28994427, 14722882875)
  | _ => (493425, 78435225, 28994427, 14722882875)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_91_42.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_83_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_83_40)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_83_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_83_40)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_83_40.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (343662, 46552220, 18404818, 7396750878)
  | _ => (343662, 46552220, 18404818, 7396750878)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 43) (b.w - 8) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_231_83_40.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 43 8 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 43 8 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p43

namespace p44
private def book : Nat → BankSpec
  | 0 => ⟨191, 71, 32, 2350000, 748⟩
  | _ => ⟨191, 71, 32, 2350000, 748⟩
private def bonds : List AQInterval := [⟨0, 163, 1, 5751116, 6950000, 34398106697, 34230579087, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_71_32.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (206580, 23247400, 9406804, 3060776620)
  | _ => (206580, 23247400, 9406804, 3060776620)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_191_71_32.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_63_30, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_63_30)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_63_30, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_63_30)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_63_30.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (122791, 10866213, 4946174, 1111209539)
  | _ => (122791, 10866213, 4946174, 1111209539)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 44) (b.w - 8) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_147_63_30.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 44 8 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 44 8 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p44

namespace p45
private def book : Nat → BankSpec
  | 0 => ⟨191, 71, 32, 2350000, 979⟩
  | _ => ⟨191, 71, 32, 2350000, 979⟩
private def bonds : List AQInterval := [⟨0, 160, 1, 5882187, 6950000, 24016550665, 24023030275, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_71_32.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (206580, 23247400, 9406804, 3060776620)
  | _ => (206580, 23247400, 9406804, 3060776620)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_191_71_32.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_63_30, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_63_30)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_63_30, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_63_30)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_63_30.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (121737, 10711275, 4902123, 1088433653)
  | _ => (121737, 10711275, 4902123, 1088433653)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 45) (b.w - 8) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_146_63_30.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 45 8 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 45 8 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p45

namespace p46
private def book : Nat → BankSpec
  | 0 => ⟨191, 71, 32, 2350000, 1086⟩
  | _ => ⟨191, 71, 32, 2350000, 1086⟩
private def bonds : List AQInterval := [⟨0, 159, 1, 6013258, 6950000, 15185725087, 15262085632, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_71_32.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (206580, 23247400, 9406804, 3060776620)
  | _ => (206580, 23247400, 9406804, 3060776620)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_191_71_32.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_63_30, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_63_30)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_63_30, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_63_30)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_63_30.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (120683, 10557391, 4858072, 1065966589)
  | _ => (120683, 10557391, 4858072, 1065966589)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 46) (b.w - 8) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_145_63_30.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 46 8 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 46 8 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p46

namespace p47
private def book : Nat → BankSpec
  | 0 => ⟨191, 71, 32, 2350000, 1131⟩
  | _ => ⟨191, 71, 32, 2350000, 1131⟩
private def bonds : List AQInterval := [⟨0, 159, 1, 6144329, 6950000, 5680930039, 5675033985, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_71_32.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (206580, 23247400, 9406804, 3060776620)
  | _ => (206580, 23247400, 9406804, 3060776620)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_191_71_32.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_63_30, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_63_30)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_63_30, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_63_30)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_63_30.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (119629, 10404561, 4814021, 1043806239)
  | _ => (119629, 10404561, 4814021, 1043806239)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 47) (b.w - 8) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_144_63_30.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 47 8 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 47 8 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p47

namespace p48
private def book : Nat → BankSpec
  | 0 => ⟨191, 71, 32, 2350000, 1238⟩
  | _ => ⟨191, 71, 32, 2350000, 1238⟩
private def bonds : List AQInterval := [⟨0, 158, 1, 6275400, 6950000, 5522700716, 5610609865, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_71_32.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (206580, 23247400, 9406804, 3060776620)
  | _ => (206580, 23247400, 9406804, 3060776620)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_191_71_32.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_63_30, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_63_30)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_63_30, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_63_30)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_63_30.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (118575, 10252785, 4769970, 1021950495)
  | _ => (118575, 10252785, 4769970, 1021950495)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 48) (b.w - 8) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_143_63_30.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 48 8 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 48 8 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p48

namespace p49
private def book : Nat → BankSpec
  | 0 => ⟨191, 71, 32, 2350000, 2262⟩
  | _ => ⟨191, 71, 32, 2350000, 2262⟩
private def bonds : List AQInterval := [⟨0, 158, 1, 6406471, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_71_32.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (206580, 23247400, 9406804, 3060776620)
  | _ => (206580, 23247400, 9406804, 3060776620)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_191_71_32.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_63_30, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_63_30)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_63_30, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_63_30)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_63_30.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (117521, 10102063, 4725919, 1000397249)
  | _ => (117521, 10102063, 4725919, 1000397249)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 49) (b.w - 8) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_142_63_30.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 49 8 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 49 8 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p49

namespace p50
private def book : Nat → BankSpec
  | 0 => ⟨191, 71, 32, 2350000, 2262⟩
  | _ => ⟨191, 71, 32, 2350000, 2262⟩
private def bonds : List AQInterval := [⟨0, 158, 1, 6537542, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_71_32.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (206580, 23247400, 9406804, 3060776620)
  | _ => (206580, 23247400, 9406804, 3060776620)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_191_71_32.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_63_30, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_63_30)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_63_30, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_63_30)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_63_30.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (116467, 9952395, 4681868, 979144393)
  | _ => (116467, 9952395, 4681868, 979144393)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 50) (b.w - 8) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_141_63_30.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 50 8 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 50 8 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p50

theorem quote {m d : ℕ} (hl : 2901 ≤ m) (hh : m ≤ 3200)
    (hdl : 6 ≤ d) (hdh : d ≤ 50)
    (reg : ¬(2 = 1 ∧
      (8 = 2 ∧ d ≤ 11 ∨ 8 = 3 ∧ 5 ≤ d ∧ d ≤ 11))) :
    Quote true m d 8 2 (tierBankHi d 8 2) := by
  interval_cases d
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

end Koala7000.Anchor25QCert.UpperRegular7045R8H2

end BundlePiece0

section BundlePiece1

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.UpperRegular7045R8H3

namespace p5
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 2350000, 2353⟩
  | _ => ⟨274, 79, 36, 2350000, 2353⟩
private def bonds : List AQInterval := [⟨0, 227, 4, 639347, 2547499, 24317580683, 23250060943, 0⟩, ⟨0, 212, 2, 2547500, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_36.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_79_36.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_33, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_33)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_33, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_71_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (310947, 47193887, 14338854, 8622320525)
  | _ => (310947, 47193887, 14338854, 8622320525)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 5) (b.w - 8) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_269_71_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 5 8 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 5 8 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p5

namespace p6
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 2350000, 2353⟩
  | _ => ⟨274, 79, 36, 2350000, 2353⟩
private def bonds : List AQInterval := [⟨0, 229, 4, 770418, 2664211, 6108380085, 5359981081, 0⟩, ⟨0, 214, 2, 2664212, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_36.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_79_36.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_33, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_33)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_33, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_71_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (309621, 46837193, 14276447, 8526369839)
  | _ => (309621, 46837193, 14276447, 8526369839)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 6) (b.w - 8) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_268_71_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 6 8 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 6 8 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p6

namespace p7
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 2350000, 2353⟩
  | _ => ⟨274, 79, 36, 2350000, 2353⟩
private def bonds : List AQInterval := [⟨0, 234, 4, 901489, 2748604, 3795805857, 3059720675, 0⟩, ⟨0, 215, 2, 2748605, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_36.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_79_36.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_33, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_33)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_33, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_71_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (308295, 46481825, 14214040, 8431131215)
  | _ => (308295, 46481825, 14214040, 8431131215)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 7) (b.w - 8) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_267_71_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 7 8 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 7 8 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p7

namespace p8
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 2350000, 2353⟩
  | _ => ⟨274, 79, 36, 2350000, 2353⟩
private def bonds : List AQInterval := [⟨0, 238, 4, 1032560, 2727246, 367447593, 0, 0⟩, ⟨0, 216, 2, 2727247, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_36.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_79_36.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_33, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_33)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_33, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_71_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (306969, 46127783, 14151633, 8336602001)
  | _ => (306969, 46127783, 14151633, 8336602001)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 8) (b.w - 8) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_266_71_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 8 8 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 8 8 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p8

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 2350000, 2353⟩
  | _ => ⟨274, 79, 36, 2350000, 2353⟩
private def bonds : List AQInterval := [⟨0, 230, 4, 1163631, 2090565, 0, 0, 0⟩, ⟨0, 234, 3, 2090566, 4525671, 18500091403, 17906787101, 0⟩, ⟨0, 228, 2, 4525672, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_36.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_79_36.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_33, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_33)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_33, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_71_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (305643, 45775067, 14089226, 8242779545)
  | _ => (305643, 45775067, 14089226, 8242779545)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 8) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_265_71_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 9 8 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 9 8 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨284, 88, 43, 2350000, 1572⟩
private def bonds : List AQInterval := [⟨0, 244, 4, 1294702, 2465421, 35216235956, 33465251495, 0⟩, ⟨0, 224, 2, 2465422, 4618935, 210543234657, 209978014252, 0⟩, ⟨0, 237, 2, 4618936, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_80_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_80_40)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_80_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_80_40)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_80_40.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (395035, 61785155, 20533620, 11536576925)
  | _ => (395035, 61785155, 20533620, 11536576925)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 8) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_80_40.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 10 8 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 10 8 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨284, 88, 43, 2350000, 1572⟩
private def bonds : List AQInterval := [⟨0, 248, 4, 1425773, 2621575, 17978520836, 16720850725, 0⟩, ⟨0, 227, 2, 2621576, 4845959, 206567264202, 205824126627, 0⟩, ⟨0, 240, 2, 4845960, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_80_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_80_40)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_80_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_80_40)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_80_40.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (393354, 61324561, 20444240, 11410374169)
  | _ => (393354, 61324561, 20444240, 11410374169)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 8) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_273_80_40.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 11 8 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 11 8 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨284, 88, 43, 2350000, 1572⟩
private def bonds : List AQInterval := [⟨0, 252, 4, 1556844, 2742151, 4843272286, 3883283122, 0⟩, ⟨0, 227, 2, 2742152, 4897406, 183880660036, 183338145398, 0⟩, ⟨0, 240, 2, 4897407, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_80_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_80_40)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_80_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_80_40)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_80_40.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (391673, 60865648, 20354860, 11285090920)
  | _ => (391673, 60865648, 20354860, 11285090920)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 8) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_272_80_40.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 12 8 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 12 8 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 2350000, 1500⟩
  | _ => ⟨300, 93, 43, 2350000, 1500⟩
private def bonds : List AQInterval := [⟨0, 263, 4, 1687915, 2711957, 53782478626, 51399689538, 0⟩, ⟨0, 262, 3, 2711958, 4309875, 74696456460, 73336832495, 0⟩, ⟨0, 247, 2, 4309876, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_93_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_300_93_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_85_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_85_40)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_85_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_85_40)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_85_40.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (463013, 75983168, 25523525, 14867762350)
  | _ => (463013, 75983168, 25523525, 14867762350)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 8) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_287_85_40.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 13 8 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 13 8 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 2350000, 1500⟩
  | _ => ⟨300, 93, 43, 2350000, 1500⟩
private def bonds : List AQInterval := [⟨0, 267, 4, 1818986, 2909884, 27830486355, 26263026032, 0⟩, ⟨0, 267, 3, 2909885, 4602800, 56828362011, 55817766453, 0⟩, ⟨0, 249, 2, 4602801, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_93_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_300_93_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_85_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_85_40)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_85_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_85_40)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_85_40.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (461127, 75441886, 25417130, 14712414416)
  | _ => (461127, 75441886, 25417130, 14712414416)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 8) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_286_85_40.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 14 8 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 14 8 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 2350000, 1500⟩
  | _ => ⟨300, 93, 43, 2350000, 1500⟩
private def bonds : List AQInterval := [⟨0, 271, 4, 1950057, 3054851, 10148493385, 9012067421, 0⟩, ⟨0, 270, 3, 3054852, 4782881, 39121532742, 38208139641, 0⟩, ⟨0, 250, 2, 4782882, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_93_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_300_93_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_85_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_85_40)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_85_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_85_40)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_85_40.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (459241, 74902490, 25310735, 14558147160)
  | _ => (459241, 74902490, 25310735, 14558147160)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 8) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_285_85_40.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 15 8 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 15 8 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 2350000, 1500⟩
  | _ => ⟨300, 93, 43, 2350000, 1500⟩
private def bonds : List AQInterval := [⟨0, 275, 4, 2081128, 3124062, 0, 0, 0⟩, ⟨0, 271, 3, 3124063, 4824846, 31357297774, 30428828171, 0⟩, ⟨0, 251, 2, 4824847, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_93_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_300_93_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_85_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_85_40)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_85_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_85_40)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_85_40.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (457355, 74364980, 25204340, 14404956810)
  | _ => (457355, 74364980, 25204340, 14404956810)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 8) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_85_40.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 16 8 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 16 8 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 2350000, 1500⟩
  | 1 => ⟨284, 88, 43, 2350000, 1572⟩
  | 2 => ⟨180, 58, 25, 2350000, 838⟩
  | _ => ⟨300, 93, 43, 2350000, 1500⟩
private def bonds : List AQInterval := [⟨0, 272, 4, 2212199, 2599542, 0, 0, 0⟩, ⟨1, 245, 3, 2599543, 3664670, 74726466100, 72744694518, 0⟩, ⟨2, 148, 1, 3664671, 6557970, 38612163206, 38540873069, 0⟩, ⟨1, 259, 2, 6557971, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | 2 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_58_25, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_58_25)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_58_25.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | 2 => (134368, 13974051, 4996862, 1722182059)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_300_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_180_58_25.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_85_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_85_40)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_80_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_80_40)
  | 2 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_50_22, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_50_22)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_85_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_85_40)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_85_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_80_40.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_50_22.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (455469, 73829356, 25097945, 14252839594)
  | 1 => (383268, 58596298, 19907960, 10672349610)
  | 2 => (92713, 8677003, 2980294, 966617067)
  | _ => (455469, 73829356, 25097945, 14252839594)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 8) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_283_85_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_267_80_40.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_163_50_22.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3200 6950000 (466, 148, 74, 2350000) 17 8 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 17 8 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 2350000, 1500⟩
  | _ => ⟨305, 100, 47, 2350000, 1500⟩
private def bonds : List AQInterval := [⟨0, 282, 4, 2343270, 3298866, 25055245898, 23707321039, 0⟩, ⟨0, 277, 3, 3298867, 4961898, 62817391828, 61631460349, 0⟩, ⟨0, 256, 2, 4961899, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_92_44, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_92_44)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_92_44, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_92_44)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_92_44.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (533610, 88439610, 31799010, 17360032620)
  | _ => (533610, 88439610, 31799010, 17360032620)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 8) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_287_92_44.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 18 8 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 18 8 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 2350000, 1500⟩
  | _ => ⟨305, 100, 47, 2350000, 1500⟩
private def bonds : List AQInterval := [⟨0, 286, 4, 2474341, 3446702, 1618585925, 285676137, 0⟩, ⟨0, 280, 3, 3446703, 5153496, 38165288371, 37100031018, 0⟩, ⟨0, 258, 2, 5153497, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_92_44, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_92_44)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_92_44, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_92_44)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_92_44.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (531405, 87806775, 31664250, 17178408975)
  | _ => (531405, 87806775, 31664250, 17178408975)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 8) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_286_92_44.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 19 8 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 19 8 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨269, 77, 38, 2350000, 2133⟩
  | 1 => ⟨180, 58, 25, 2350000, 838⟩
  | _ => ⟨269, 77, 38, 2350000, 2133⟩
private def bonds : List AQInterval := [⟨0, 241, 3, 2605412, 4081361, 4410626438, 3900836591, 0⟩, ⟨1, 150, 1, 4081362, 6950000, 26686017868, 26618191223, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_77_38, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_77_38)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_58_25, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_58_25)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_77_38, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_77_38)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_77_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_58_25.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (361140, 55322540, 18072860, 10134431840)
  | 1 => (134368, 13974051, 4996862, 1722182059)
  | _ => (361140, 55322540, 18072860, 10134431840)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_269_77_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_180_58_25.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_69_35, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_69_35)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_50_22, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_50_22)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_69_35, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_69_35)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_69_35.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_50_22.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (271530, 38357130, 12180630, 6497680560)
  | 1 => (90712, 8352841, 2914330, 914101489)
  | _ => (271530, 38357130, 12180630, 6497680560)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 8) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_249_69_35.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_160_50_22.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 20 8 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 20 8 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨269, 81, 40, 2350000, 2350⟩
  | 1 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨269, 81, 40, 2350000, 2350⟩
private def bonds : List AQInterval := [⟨0, 244, 3, 2736483, 4325615, 17302841594, 16463116591, 0⟩, ⟨1, 246, 2, 4325616, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_81_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_81_40)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_81_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_81_40)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_81_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (395199, 60910010, 20780809, 11178859510)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | _ => (395199, 60910010, 20780809, 11178859510)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_269_81_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_73_37, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_73_37)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_80_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_80_40)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_73_37, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_73_37)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_73_37.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_80_40.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (298775, 42336066, 14161232, 7158145652)
  | 1 => (376544, 56811076, 19550440, 10198364764)
  | _ => (298775, 42336066, 14161232, 7158145652)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 8) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_248_73_37.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_263_80_40.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 21 8 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 21 8 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨355, 103, 47, 2350000, 2458⟩
  | 1 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨355, 103, 47, 2350000, 2458⟩
private def bonds : List AQInterval := [⟨0, 328, 4, 2867554, 4376654, 18150676959, 16487912447, 0⟩, ⟨1, 247, 2, 4376655, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_103_47, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_103_47)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_103_47, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_103_47)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_103_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (833112, 168697200, 55607664, 40788904968)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | _ => (833112, 168697200, 55607664, 40788904968)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_355_103_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_95_44, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_95_44)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_80_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_80_40)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_95_44, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_95_44)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_95_44.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_80_40.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (670410, 127084620, 41322660, 28807883130)
  | 1 => (374863, 56368973, 19461060, 10082091675)
  | _ => (670410, 127084620, 41322660, 28807883130)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 8) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_333_95_44.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_262_80_40.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 22 8 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 22 8 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨355, 112, 51, 2350000, 2467⟩
  | 1 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨355, 112, 51, 2350000, 2467⟩
private def bonds : List AQInterval := [⟨0, 329, 4, 2998625, 4470647, 89123648346, 82225565510, 0⟩, ⟨1, 247, 2, 4470648, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_112_51, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_112_51)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_112_51, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_112_51)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_112_51.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (967200, 197880254, 70040308, 48001409794)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | _ => (967200, 197880254, 70040308, 48001409794)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_355_112_51.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_104_48, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_104_48)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_80_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_80_40)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_104_48, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_104_48)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_104_48.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_80_40.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (784833, 150030650, 52825136, 34028584394)
  | 1 => (373182, 55928551, 19371680, 9966701111)
  | _ => (784833, 150030650, 52825136, 34028584394)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 8) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_332_104_48.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_261_80_40.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 23 8 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 23 8 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨267, 84, 38, 2350000, 2137⟩
  | 1 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨267, 84, 38, 2350000, 2137⟩
private def bonds : List AQInterval := [⟨0, 249, 3, 3129696, 4634614, 5289692805, 4661652863, 0⟩, ⟨1, 248, 2, 4634615, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_84_38, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_84_38)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_84_38, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_84_38)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_84_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (414258, 63718135, 22467406, 11627995379)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | _ => (414258, 63718135, 22467406, 11627995379)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_267_84_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_76_35, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_76_35)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_80_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_80_40)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_76_35, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_76_35)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_76_35.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_80_40.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (311472, 43569162, 15300768, 7235528958)
  | 1 => (371501, 55489810, 19282300, 9852189710)
  | _ => (311472, 43569162, 15300768, 7235528958)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 8) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_243_76_35.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_260_80_40.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 24 8 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 24 8 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨269, 87, 43, 2350000, 2356⟩
  | 1 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨269, 87, 43, 2350000, 2356⟩
private def bonds : List AQInterval := [⟨0, 255, 3, 3260767, 4956410, 0, 0, 0⟩, ⟨1, 248, 2, 4956411, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_87_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_87_43)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_87_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_87_43)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_87_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (448470, 69746820, 25283280, 12838141470)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | _ => (448470, 69746820, 25283280, 12838141470)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_269_87_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_40)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_80_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_80_40)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_40)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_80_40.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (337020, 47548520, 17245420, 7940295340)
  | 1 => (369820, 55052750, 19192920, 9738554110)
  | _ => (337020, 47548520, 17245420, 7940295340)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 8) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_244_79_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_259_80_40.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 25 8 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 25 8 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p25

namespace p26
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2350000, 1937⟩
  | 1 => ⟨259, 90, 44, 2350000, 1384⟩
  | _ => ⟨284, 88, 43, 2350000, 1937⟩
private def bonds : List AQInterval := [⟨0, 263, 3, 3391838, 4542033, 21162265909, 20442282924, 0⟩, ⟨1, 241, 2, 4542034, 6950000, 97390435795, 96928722169, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_90_44, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_90_44)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_90_44.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (454725, 68745255, 26456985, 12224374995)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_259_90_44.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_80_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_80_40)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_82_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_82_41)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_80_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_80_40)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_80_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_82_41.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (368139, 54617371, 19103540, 9625790949)
  | 1 => (340452, 46382763, 18037663, 7425714555)
  | _ => (368139, 54617371, 19103540, 9625790949)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 26) (b.w - 8) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_258_80_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_233_82_41.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 26 8 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 26 8 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p26

namespace p27
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2350000, 1801⟩
  | 1 => ⟨269, 87, 43, 2350000, 1434⟩
  | _ => ⟨284, 88, 43, 2350000, 1801⟩
private def bonds : List AQInterval := [⟨0, 265, 3, 3522909, 4586711, 4697907658, 3981350661, 0⟩, ⟨1, 248, 2, 4586712, 6950000, 99615890655, 99253147188, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_87_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_87_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_87_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (448470, 69746820, 25283280, 12838141470)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_269_87_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_80_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_80_40)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_40)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_80_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_80_40)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_80_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_40.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (366458, 54183673, 19014160, 9513896865)
  | 1 => (333740, 46749840, 17073220, 7745815940)
  | _ => (366458, 54183673, 19014160, 9513896865)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 27) (b.w - 8) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_257_80_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_242_79_40.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 27 8 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 27 8 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p27

namespace p28
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2350000, 372⟩
  | 1 => ⟨300, 93, 43, 2350000, 1386⟩
  | 2 => ⟨269, 87, 43, 2350000, 1348⟩
  | _ => ⟨284, 88, 43, 2350000, 372⟩
private def bonds : List AQInterval := [⟨0, 270, 3, 3653980, 3678024, 0, 0, 0⟩, ⟨1, 280, 3, 3678025, 4681993, 36475539094, 35645930630, 0⟩, ⟨2, 249, 2, 4681994, 6950000, 85703894530, 85294304902, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
  | 2 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_87_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_87_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_93_43.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_87_43.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (571098, 98518706, 34375264, 20185283404)
  | 2 => (448470, 69746820, 25283280, 12838141470)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_300_93_43.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_269_87_43.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_80_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_80_40)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_85_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_85_40)
  | 2 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_40)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_80_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_80_40)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_80_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_85_40.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_40.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (364777, 53751656, 18924780, 9402868496)
  | 1 => (434723, 68061968, 23927600, 12649298270)
  | 2 => (332100, 46352960, 16987120, 7649770980)
  | _ => (364777, 53751656, 18924780, 9402868496)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 28) (b.w - 8) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_256_80_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_272_85_40.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_241_79_40.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3200 6950000 (466, 148, 74, 2350000) 28 8 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 28 8 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p28

namespace p29
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 2350000, 1585⟩
  | 1 => ⟨300, 93, 43, 2350000, 1500⟩
  | _ => ⟨300, 93, 43, 2350000, 1585⟩
private def bonds : List AQInterval := [⟨0, 280, 3, 3785051, 4912968, 13128309091, 12316976356, 0⟩, ⟨1, 261, 2, 4912969, 6950000, 11229648033, 10752716038, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_93_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (571098, 98518706, 34375264, 20185283404)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_300_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_300_93_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_85_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_85_40)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_85_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_85_40)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_85_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_85_40)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_85_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_85_40.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (432837, 67548976, 23821205, 12509764446)
  | 1 => (432837, 67548976, 23821205, 12509764446)
  | _ => (432837, 67548976, 23821205, 12509764446)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 29) (b.w - 8) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_271_85_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_271_85_40.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 29 8 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 29 8 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p29

namespace p30
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 2350000, 1875⟩
  | 1 => ⟨300, 93, 43, 2350000, 1500⟩
  | _ => ⟨300, 93, 43, 2350000, 1875⟩
private def bonds : List AQInterval := [⟨0, 282, 3, 3916122, 5079291, 16655645748, 15922931767, 0⟩, ⟨1, 262, 2, 5079292, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_93_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (571098, 98518706, 34375264, 20185283404)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_300_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_300_93_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_85_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_85_40)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_85_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_85_40)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_85_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_85_40)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_85_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_85_40.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (430951, 67037870, 23714810, 12371254720)
  | 1 => (430951, 67037870, 23714810, 12371254720)
  | _ => (430951, 67037870, 23714810, 12371254720)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 30) (b.w - 8) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_270_85_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_270_85_40.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 30 8 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 30 8 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p30

namespace p31
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 2350000, 1500⟩
  | _ => ⟨300, 93, 43, 2350000, 1500⟩
private def bonds : List AQInterval := [⟨0, 290, 3, 4047193, 5083494, 0, 0, 0⟩, ⟨0, 262, 2, 5083495, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_93_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_300_93_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_85_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_85_40)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_85_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_85_40)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_85_40.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (429065, 66528650, 23608415, 12233765320)
  | _ => (429065, 66528650, 23608415, 12233765320)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 31) (b.w - 8) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_269_85_40.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 31 8 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 31 8 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 2350000, 1870⟩
  | 1 => ⟨305, 100, 47, 2350000, 1500⟩
  | _ => ⟨305, 100, 47, 2350000, 1870⟩
private def bonds : List AQInterval := [⟨0, 293, 3, 4178264, 5647437, 19059505892, 18109621507, 0⟩, ⟨1, 265, 2, 5647438, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_100_47)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_100_47)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_100_47.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_305_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_305_100_47.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_92_44, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_92_44)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_92_44, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_92_44)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_92_44, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_92_44)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_92_44.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_92_44.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (502740, 79780575, 29912370, 14930671665)
  | 1 => (502740, 79780575, 29912370, 14930671665)
  | _ => (502740, 79780575, 29912370, 14930671665)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 32) (b.w - 8) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_273_92_44.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_273_92_44.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 32 8 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 32 8 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p32

namespace p33
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 2350000, 1850⟩
  | 1 => ⟨305, 100, 47, 2350000, 1500⟩
  | _ => ⟨305, 100, 47, 2350000, 1850⟩
private def bonds : List AQInterval := [⟨0, 295, 3, 4309335, 5732294, 0, 0, 0⟩, ⟨1, 265, 2, 5732295, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_100_47)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_100_47)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_100_47.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_305_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_305_100_47.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_92_44, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_92_44)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_92_44, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_92_44)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_92_44, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_92_44)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_92_44.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_92_44.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (500535, 79178610, 29777610, 14766335220)
  | 1 => (500535, 79178610, 29777610, 14766335220)
  | _ => (500535, 79178610, 29777610, 14766335220)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 33) (b.w - 8) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_272_92_44.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_272_92_44.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 33 8 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 33 8 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p33

namespace p34
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 2350000, 1500⟩
  | _ => ⟨305, 100, 47, 2350000, 1500⟩
private def bonds : List AQInterval := [⟨0, 306, 3, 4440406, 5726646, 0, 0, 0⟩, ⟨0, 266, 2, 5726647, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_92_44, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_92_44)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_92_44, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_92_44)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_92_44.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (498330, 78578850, 29642850, 14603200500)
  | _ => (498330, 78578850, 29642850, 14603200500)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 34) (b.w - 8) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_271_92_44.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 34 8 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 34 8 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p34

namespace p35
private def book : Nat → BankSpec
  | 0 => ⟨309, 101, 48, 2350000, 1669⟩
  | 1 => ⟨305, 100, 47, 2350000, 1500⟩
  | _ => ⟨309, 101, 48, 2350000, 1669⟩
private def bonds : List AQInterval := [⟨0, 296, 3, 4571477, 5250403, 0, 0, 0⟩, ⟨1, 267, 2, 5250404, 6950000, 33822383324, 33210591066, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_101_48, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_101_48)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_101_48, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_101_48)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_101_48.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_100_47.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (686637, 122837022, 44896299, 25979821560)
  | 1 => (663552, 117216936, 42927440, 24474067704)
  | _ => (686637, 122837022, 44896299, 25979821560)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_309_101_48.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_305_100_47.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_45, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_45)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_92_44, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_92_44)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_45, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_45)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_93_45.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_92_44.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (515039, 82110966, 30984496, 15428125104)
  | 1 => (496125, 77981295, 29508090, 14441263095)
  | _ => (515039, 82110966, 30984496, 15428125104)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 35) (b.w - 8) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_93_45.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_270_92_44.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 35 8 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 35 8 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p35

namespace p36
private def book : Nat → BankSpec
  | 0 => ⟨217, 80, 36, 2350000, 2297⟩
  | _ => ⟨217, 80, 36, 2350000, 2297⟩
private def bonds : List AQInterval := [⟨0, 212, 2, 4702548, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_80_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_80_36)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_80_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_80_36)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_80_36.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (296370, 37848225, 15217212, 5657636145)
  | _ => (296370, 37848225, 15217212, 5657636145)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_217_80_36.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_72_33, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_72_33)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_72_33, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_72_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_72_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (198560, 21387700, 9156710, 2679109900)
  | _ => (198560, 21387700, 9156710, 2679109900)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 36) (b.w - 8) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_181_72_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 36 8 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 36 8 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p36

namespace p37
private def book : Nat → BankSpec
  | 0 => ⟨217, 80, 36, 2350000, 2297⟩
  | 1 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨217, 80, 36, 2350000, 2297⟩
private def bonds : List AQInterval := [⟨0, 217, 2, 4833619, 6928498, 0, 0, 0⟩, ⟨1, 263, 2, 6928499, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_80_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_80_36)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_80_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_80_36)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_80_36.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (296370, 37848225, 15217212, 5657636145)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | _ => (296370, 37848225, 15217212, 5657636145)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_217_80_36.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_72_33, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_72_33)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_80_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_80_40)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_72_33, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_72_33)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_72_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_80_40.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (197200, 21141540, 9091855, 2634554940)
  | 1 => (349648, 49939148, 18120360, 8442015620)
  | _ => (197200, 21141540, 9091855, 2634554940)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 37) (b.w - 8) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_180_72_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_247_80_40.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 37 8 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 37 8 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p37

namespace p38
private def book : Nat → BankSpec
  | 0 => ⟨223, 83, 38, 2350000, 2306⟩
  | _ => ⟨223, 83, 38, 2350000, 2306⟩
private def bonds : List AQInterval := [⟨0, 215, 2, 4964690, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_83_38, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_83_38)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_83_38, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_83_38)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_83_38.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (327405, 43027595, 17461470, 6612745295)
  | _ => (327405, 43027595, 17461470, 6612745295)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_223_83_38.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_75_35, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_75_35)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_75_35, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_75_35)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_75_35.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (219186, 24201480, 10535460, 3102007110)
  | _ => (219186, 24201480, 10535460, 3102007110)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 38) (b.w - 8) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_185_75_35.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 38 8 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 38 8 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p38

namespace p39
private def book : Nat → BankSpec
  | 0 => ⟨223, 83, 38, 2350000, 2306⟩
  | _ => ⟨223, 83, 38, 2350000, 2306⟩
private def bonds : List AQInterval := [⟨0, 219, 2, 5095761, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_83_38, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_83_38)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_83_38, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_83_38)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_83_38.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (327405, 43027595, 17461470, 6612745295)
  | _ => (327405, 43027595, 17461470, 6612745295)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_223_83_38.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_75_35, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_75_35)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_75_35, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_75_35)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_75_35.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (217710, 23928420, 10462050, 3051491010)
  | _ => (217710, 23928420, 10462050, 3051491010)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 39) (b.w - 8) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_184_75_35.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 39 8 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 39 8 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p39

namespace p40
private def book : Nat → BankSpec
  | 0 => ⟨274, 91, 42, 2350000, 1090⟩
  | 1 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨274, 91, 42, 2350000, 1090⟩
private def bonds : List AQInterval := [⟨0, 254, 2, 5226832, 6498232, 63190855270, 62862433090, 0⟩, ⟨1, 258, 2, 6498233, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_42)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_42)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_91_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (493425, 78435225, 28994427, 14722882875)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | _ => (493425, 78435225, 28994427, 14722882875)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_91_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_83_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_83_39)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_80_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_80_40)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_83_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_83_39)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_83_39.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_80_40.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (348300, 47706600, 18640140, 7673465100)
  | 1 => (344605, 48698570, 17852220, 8136830070)
  | _ => (348300, 47706600, 18640140, 7673465100)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 40) (b.w - 8) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_234_83_39.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_244_80_40.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 40 8 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 40 8 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p40

namespace p41
private def book : Nat → BankSpec
  | 0 => ⟨274, 91, 42, 2350000, 1304⟩
  | 1 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨274, 91, 42, 2350000, 1304⟩
private def bonds : List AQInterval := [⟨0, 256, 2, 5357903, 6820711, 67608846810, 67160919924, 0⟩, ⟨1, 262, 2, 6820712, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_42)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_42)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_91_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (493425, 78435225, 28994427, 14722882875)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | _ => (493425, 78435225, 28994427, 14722882875)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_91_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_83_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_83_39)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_80_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_80_40)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_83_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_83_39)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_83_39.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_80_40.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (346500, 47285400, 18541000, 7574904300)
  | 1 => (342924, 48288406, 17762840, 8036750054)
  | _ => (346500, 47285400, 18541000, 7574904300)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 41) (b.w - 8) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_233_83_39.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_243_80_40.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 41 8 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 41 8 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p41

namespace p42
private def book : Nat → BankSpec
  | 0 => ⟨274, 91, 42, 2350000, 1315⟩
  | _ => ⟨274, 91, 42, 2350000, 1315⟩
private def bonds : List AQInterval := [⟨0, 257, 2, 5488974, 6950000, 52559451035, 52147350017, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_42)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_42)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_91_42.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (493425, 78435225, 28994427, 14722882875)
  | _ => (493425, 78435225, 28994427, 14722882875)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_91_42.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_83_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_83_39)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_83_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_83_39)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_83_39.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (344700, 46866000, 18441860, 7477184100)
  | _ => (344700, 46866000, 18441860, 7477184100)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 42) (b.w - 8) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_232_83_39.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 42 8 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 42 8 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p42

namespace p43
private def book : Nat → BankSpec
  | 0 => ⟨274, 91, 42, 2350000, 965⟩
  | _ => ⟨274, 91, 42, 2350000, 965⟩
private def bonds : List AQInterval := [⟨0, 260, 2, 5620045, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_42)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_42)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_91_42.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (493425, 78435225, 28994427, 14722882875)
  | _ => (493425, 78435225, 28994427, 14722882875)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_91_42.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_83_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_83_39)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_83_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_83_39)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_83_39.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (342900, 46448400, 18342720, 7380300900)
  | _ => (342900, 46448400, 18342720, 7380300900)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 43) (b.w - 8) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_231_83_39.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 43 8 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 43 8 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p43

namespace p44
private def book : Nat → BankSpec
  | 0 => ⟨191, 71, 32, 2350000, 748⟩
  | _ => ⟨191, 71, 32, 2350000, 748⟩
private def bonds : List AQInterval := [⟨0, 163, 1, 5751116, 6950000, 31409416606, 31242511556, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_71_32.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (206580, 23247400, 9406804, 3060776620)
  | _ => (206580, 23247400, 9406804, 3060776620)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_191_71_32.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_63_29, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_63_29)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_63_29, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_63_29)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_63_29.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (122325, 10824625, 4917520, 1106970725)
  | _ => (122325, 10824625, 4917520, 1106970725)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 44) (b.w - 8) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_147_63_29.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 44 8 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 44 8 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p44

namespace p45
private def book : Nat → BankSpec
  | 0 => ⟨191, 71, 32, 2350000, 979⟩
  | _ => ⟨191, 71, 32, 2350000, 979⟩
private def bonds : List AQInterval := [⟨0, 160, 1, 5882187, 6950000, 25362218990, 25368422463, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_71_32.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (206580, 23247400, 9406804, 3060776620)
  | _ => (206580, 23247400, 9406804, 3060776620)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_191_71_32.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_63_29, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_63_29)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_63_29, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_63_29)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_63_29.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (121275, 10670275, 4873715, 1084281275)
  | _ => (121275, 10670275, 4873715, 1084281275)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 45) (b.w - 8) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_146_63_29.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 45 8 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 45 8 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p45

namespace p46
private def book : Nat → BankSpec
  | 0 => ⟨191, 71, 32, 2350000, 1086⟩
  | _ => ⟨191, 71, 32, 2350000, 1086⟩
private def bonds : List AQInterval := [⟨0, 159, 1, 6013258, 6950000, 17555087317, 17630956186, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_71_32.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (206580, 23247400, 9406804, 3060776620)
  | _ => (206580, 23247400, 9406804, 3060776620)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_191_71_32.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_63_29, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_63_29)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_63_29, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_63_29)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_63_29.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (120225, 10516975, 4829910, 1061899475)
  | _ => (120225, 10516975, 4829910, 1061899475)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 46) (b.w - 8) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_145_63_29.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 46 8 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 46 8 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p46

namespace p47
private def book : Nat → BankSpec
  | 0 => ⟨191, 71, 32, 2350000, 1131⟩
  | _ => ⟨191, 71, 32, 2350000, 1131⟩
private def bonds : List AQInterval := [⟨0, 159, 1, 6144329, 6950000, 5995097946, 5989136847, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_71_32.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (206580, 23247400, 9406804, 3060776620)
  | _ => (206580, 23247400, 9406804, 3060776620)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_191_71_32.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_63_29, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_63_29)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_63_29, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_63_29)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_63_29.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (119175, 10364725, 4786105, 1039823225)
  | _ => (119175, 10364725, 4786105, 1039823225)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 47) (b.w - 8) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_144_63_29.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 47 8 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 47 8 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p47

namespace p48
private def book : Nat → BankSpec
  | 0 => ⟨191, 71, 32, 2350000, 2262⟩
  | _ => ⟨191, 71, 32, 2350000, 2262⟩
private def bonds : List AQInterval := [⟨0, 159, 1, 6275400, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_71_32.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (206580, 23247400, 9406804, 3060776620)
  | _ => (206580, 23247400, 9406804, 3060776620)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_191_71_32.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_63_29, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_63_29)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_63_29, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_63_29)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_63_29.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (118125, 10213525, 4742300, 1018050425)
  | _ => (118125, 10213525, 4742300, 1018050425)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 48) (b.w - 8) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_143_63_29.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 48 8 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 48 8 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p48

namespace p49
private def book : Nat → BankSpec
  | 0 => ⟨191, 71, 32, 2350000, 2262⟩
  | _ => ⟨191, 71, 32, 2350000, 2262⟩
private def bonds : List AQInterval := [⟨0, 159, 1, 6406471, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_71_32.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (206580, 23247400, 9406804, 3060776620)
  | _ => (206580, 23247400, 9406804, 3060776620)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_191_71_32.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_63_29, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_63_29)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_63_29, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_63_29)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_63_29.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (117075, 10063375, 4698495, 996578975)
  | _ => (117075, 10063375, 4698495, 996578975)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 49) (b.w - 8) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_142_63_29.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 49 8 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 49 8 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p49

namespace p50
private def book : Nat → BankSpec
  | 0 => ⟨191, 71, 32, 2350000, 2262⟩
  | _ => ⟨191, 71, 32, 2350000, 2262⟩
private def bonds : List AQInterval := [⟨0, 159, 1, 6537542, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_71_32.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (206580, 23247400, 9406804, 3060776620)
  | _ => (206580, 23247400, 9406804, 3060776620)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_191_71_32.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_63_29, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_63_29)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_63_29, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_63_29)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_63_29.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (116025, 9914275, 4654690, 975406775)
  | _ => (116025, 9914275, 4654690, 975406775)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 50) (b.w - 8) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_141_63_29.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 50 8 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 50 8 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p50

theorem quote {m d : ℕ} (hl : 2901 ≤ m) (hh : m ≤ 3200)
    (hdl : 5 ≤ d) (hdh : d ≤ 50)
    (reg : ¬(3 = 1 ∧
      (8 = 2 ∧ d ≤ 11 ∨ 8 = 3 ∧ 5 ≤ d ∧ d ≤ 11))) :
    Quote true m d 8 3 (tierBankHi d 8 3) := by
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

end Koala7000.Anchor25QCert.UpperRegular7045R8H3

end BundlePiece1

section BundlePiece2

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.UpperRegular7045R8H4

namespace p4
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 2350000, 2353⟩
  | _ => ⟨274, 79, 36, 2350000, 2353⟩
private def bonds : List AQInterval := [⟨0, 225, 4, 508276, 2445433, 24298510989, 23441903326, 0⟩, ⟨0, 212, 2, 2445434, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_36.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_79_36.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_71_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (310860, 47336080, 14304488, 8679487300)
  | _ => (310860, 47336080, 14304488, 8679487300)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 4) (b.w - 8) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_270_71_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 4 8 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 4 8 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p4

namespace p5
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 2350000, 2353⟩
  | _ => ⟨274, 79, 36, 2350000, 2353⟩
private def bonds : List AQInterval := [⟨0, 228, 4, 639347, 2567089, 10105669529, 9360563849, 0⟩, ⟨0, 213, 2, 2567090, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_36.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_79_36.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_71_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (309540, 46979680, 14242492, 8583259300)
  | _ => (309540, 46979680, 14242492, 8583259300)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 5) (b.w - 8) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_269_71_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 5 8 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 5 8 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p5

namespace p6
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 2350000, 2353⟩
  | _ => ⟨274, 79, 36, 2350000, 2353⟩
private def bonds : List AQInterval := [⟨0, 231, 4, 770418, 2644493, 0, 0, 0⟩, ⟨0, 214, 2, 2644494, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_36.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_79_36.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_71_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (308220, 46624600, 14180496, 8487742780)
  | _ => (308220, 46624600, 14180496, 8487742780)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 6) (b.w - 8) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_268_71_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 6 8 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 6 8 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p6

namespace p7
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 2350000, 2353⟩
  | _ => ⟨274, 79, 36, 2350000, 2353⟩
private def bonds : List AQInterval := [⟨0, 236, 4, 901489, 2607373, 363245863, 0, 0⟩, ⟨0, 216, 2, 2607374, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_36.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_79_36.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_71_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (306900, 46270840, 14118500, 8392935100)
  | _ => (306900, 46270840, 14118500, 8392935100)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 7) (b.w - 8) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_267_71_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 7 8 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 7 8 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p7

namespace p8
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 2350000, 2353⟩
  | _ => ⟨274, 79, 36, 2350000, 2353⟩
private def bonds : List AQInterval := [⟨0, 227, 4, 1032560, 2008174, 0, 0, 0⟩, ⟨0, 234, 3, 2008175, 4483395, 23041893082, 22429491976, 0⟩, ⟨0, 228, 2, 4483396, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_36.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_79_36.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_71_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (305580, 45918400, 14056504, 8298833620)
  | _ => (305580, 45918400, 14056504, 8298833620)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 8) (b.w - 8) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_266_71_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 8 8 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 8 8 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p8

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨284, 88, 43, 2350000, 1572⟩
private def bonds : List AQInterval := [⟨0, 240, 4, 1163631, 2266757, 55716258107, 52967383936, 0⟩, ⟨0, 244, 3, 2266758, 4001756, 65750678403, 64859870885, 0⟩, ⟨0, 234, 2, 4001757, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_80_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_80_39)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_80_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_80_39)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_80_39.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (396480, 62210260, 20604120, 11656752940)
  | _ => (396480, 62210260, 20604120, 11656752940)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 8) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_275_80_39.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 9 8 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 9 8 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨284, 88, 43, 2350000, 1572⟩
private def bonds : List AQInterval := [⟨0, 245, 4, 1294702, 2475795, 36574021312, 34826077066, 0⟩, ⟨0, 225, 2, 2475796, 4678426, 215382189913, 214601803592, 0⟩, ⟨0, 238, 2, 4678427, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_80_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_80_39)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_80_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_80_39)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_80_39.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (394800, 61748260, 20514820, 11529702940)
  | _ => (394800, 61748260, 20514820, 11529702940)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 8) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_80_39.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 10 8 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 10 8 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨284, 88, 43, 2350000, 1572⟩
private def bonds : List AQInterval := [⟨0, 248, 4, 1425773, 2626795, 14550093918, 13293137553, 0⟩, ⟨0, 227, 2, 2626796, 4876666, 200368223430, 199796507843, 0⟩, ⟨0, 240, 2, 4876667, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_80_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_80_39)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_80_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_80_39)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_80_39.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (393120, 61287940, 20425520, 11403575260)
  | _ => (393120, 61287940, 20425520, 11403575260)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 8) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_273_80_39.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 11 8 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 11 8 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 2350000, 1500⟩
  | _ => ⟨300, 93, 43, 2350000, 1500⟩
private def bonds : List AQInterval := [⟨0, 261, 4, 1556844, 2627133, 57266865162, 55016053855, 0⟩, ⟨0, 261, 3, 2627134, 4250504, 75940660296, 74794019973, 0⟩, ⟨0, 247, 2, 4250505, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_93_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_300_93_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_85_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_85_39)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_85_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_85_39)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_85_39.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (463420, 76281940, 25507920, 14976318760)
  | _ => (463420, 76281940, 25507920, 14976318760)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 8) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_288_85_39.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 12 8 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 12 8 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 2350000, 1500⟩
  | _ => ⟨300, 93, 43, 2350000, 1500⟩
private def bonds : List AQInterval := [⟨0, 265, 4, 1687915, 2810823, 33600258707, 32236253471, 0⟩, ⟨0, 265, 3, 2810824, 4517434, 48820671266, 47758597849, 0⟩, ⟨0, 248, 2, 4517435, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_93_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_300_93_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_85_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_85_39)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_85_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_85_39)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_85_39.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (461540, 75740500, 25402020, 14820384040)
  | _ => (461540, 75740500, 25402020, 14820384040)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 8) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_287_85_39.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 13 8 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 13 8 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 2350000, 1500⟩
  | _ => ⟨300, 93, 43, 2350000, 1500⟩
private def bonds : List AQInterval := [⟨0, 268, 4, 1818986, 2951759, 10412027931, 9278188233, 0⟩, ⟨0, 268, 3, 2951760, 4686693, 34561819691, 33533695450, 0⟩, ⟨0, 249, 2, 4686694, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_93_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_300_93_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_85_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_85_39)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_85_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_85_39)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_85_39.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (459660, 75200940, 25296120, 14665530320)
  | _ => (459660, 75200940, 25296120, 14665530320)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 8) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_286_85_39.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 14 8 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 14 8 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 2350000, 1500⟩
  | _ => ⟨300, 93, 43, 2350000, 1500⟩
private def bonds : List AQInterval := [⟨0, 272, 4, 1950057, 3035813, 0, 0, 0⟩, ⟨0, 270, 3, 3035814, 4761348, 34205896515, 33120452378, 0⟩, ⟨0, 250, 2, 4761349, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_93_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_300_93_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_85_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_85_39)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_85_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_85_39)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_85_39.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (457780, 74663260, 25190220, 14511753840)
  | _ => (457780, 74663260, 25190220, 14511753840)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 8) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_285_85_39.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 15 8 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 15 8 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 2350000, 1500⟩
  | _ => ⟨300, 93, 43, 2350000, 1500⟩
private def bonds : List AQInterval := [⟨0, 269, 4, 2081128, 2613650, 0, 0, 0⟩, ⟨0, 254, 3, 2613651, 3586803, 99270809828, 95604766092, 0⟩, ⟨0, 254, 2, 3586804, 6321992, 172842354372, 172279714286, 0⟩, ⟨0, 267, 2, 6321993, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_93_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_300_93_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_85_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_85_39)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_85_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_85_39)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_85_39.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (455900, 74127460, 25084320, 14359050840)
  | _ => (455900, 74127460, 25084320, 14359050840)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 8) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_85_39.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 16 8 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 16 8 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 2350000, 1500⟩
  | _ => ⟨305, 100, 47, 2350000, 1500⟩
private def bonds : List AQInterval := [⟨0, 278, 4, 2212199, 3088520, 40536133650, 38533598859, 0⟩, ⟨0, 272, 3, 3088521, 4635253, 85186010184, 83729034619, 0⟩, ⟨0, 254, 2, 4635254, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_92_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_92_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_92_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_92_43)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_92_43.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (534600, 88871750, 31824430, 17503060850)
  | _ => (534600, 88871750, 31824430, 17503060850)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 8) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_288_92_43.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 17 8 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 17 8 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 2350000, 1500⟩
  | _ => ⟨305, 100, 47, 2350000, 1500⟩
private def bonds : List AQInterval := [⟨0, 282, 4, 2343270, 3305137, 10061589830, 8716786902, 0⟩, ⟨0, 278, 3, 3305138, 4982166, 65227366330, 63672086929, 0⟩, ⟨0, 256, 2, 4982167, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_92_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_92_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_92_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_92_43)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_92_43.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (532400, 88238150, 31690120, 17320584050)
  | _ => (532400, 88238150, 31690120, 17320584050)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 8) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_287_92_43.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 18 8 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 18 8 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 2350000, 1500⟩
  | 1 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨305, 100, 47, 2350000, 1500⟩
private def bonds : List AQInterval := [⟨0, 282, 4, 2474341, 2833841, 0, 0, 0⟩, ⟨1, 252, 3, 2833842, 4107323, 39857998867, 38786560519, 0⟩, ⟨1, 245, 2, 4107324, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_100_47)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_100_47)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_305_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_92_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_92_43)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_80_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_80_39)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_92_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_92_43)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_92_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_80_39.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (530200, 87606750, 31555810, 17139372250)
  | 1 => (379680, 57665860, 19711120, 10427354140)
  | _ => (530200, 87606750, 31555810, 17139372250)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 8) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_286_92_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_265_80_39.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 19 8 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 19 8 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 2350000, 2140⟩
  | 1 => ⟨274, 79, 36, 2350000, 2353⟩
  | _ => ⟨274, 79, 36, 2350000, 2140⟩
private def bonds : List AQInterval := [⟨0, 245, 3, 2605412, 4090232, 18889565208, 17946893711, 0⟩, ⟨1, 228, 2, 4090233, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_36.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_36.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | 1 => (383394, 59872956, 19610370, 11174625374)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_79_36.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_79_36.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_71_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_71_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (289740, 41792080, 13312552, 7223738500)
  | 1 => (289740, 41792080, 13312552, 7223738500)
  | _ => (289740, 41792080, 13312552, 7223738500)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 8) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_254_71_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_254_71_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 20 8 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 20 8 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 2350000, 2140⟩
  | 1 => ⟨274, 79, 36, 2350000, 2353⟩
  | _ => ⟨274, 79, 36, 2350000, 2140⟩
private def bonds : List AQInterval := [⟨0, 247, 3, 2736483, 4179484, 7288656934, 6734740561, 0⟩, ⟨1, 229, 2, 4179485, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_36.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_36.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | 1 => (383394, 59872956, 19610370, 11174625374)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_79_36.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_79_36.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_71_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_71_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (288420, 41456800, 13250556, 7138577380)
  | 1 => (288420, 41456800, 13250556, 7138577380)
  | _ => (288420, 41456800, 13250556, 7138577380)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 8) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_253_71_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_253_71_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 21 8 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 21 8 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨269, 81, 38, 2350000, 2137⟩
  | 1 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨269, 81, 38, 2350000, 2137⟩
private def bonds : List AQInterval := [⟨0, 246, 3, 2867554, 4464347, 1095162157, 515411789, 0⟩, ⟨1, 247, 2, 4464348, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_81_38, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_81_38)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_81_38, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_81_38)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_81_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (393822, 60696922, 20670884, 11139840140)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | _ => (393822, 60696922, 20670884, 11139840140)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_269_81_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_73_34, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_73_34)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_80_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_80_39)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_73_34, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_73_34)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_73_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_80_39.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (296100, 41807500, 14001890, 7041442800)
  | 1 => (374640, 56335300, 19443220, 10076082940)
  | _ => (296100, 41807500, 14001890, 7041442800)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 8) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_247_73_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_262_80_39.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 22 8 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 22 8 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨267, 84, 38, 2350000, 2137⟩
  | 1 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨267, 84, 38, 2350000, 2137⟩
private def bonds : List AQInterval := [⟨0, 247, 3, 2998625, 4621039, 1061041202, 411594600, 0⟩, ⟨1, 247, 2, 4621040, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_84_38, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_84_38)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_84_38, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_84_38)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_84_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (414258, 63718135, 22467406, 11627995379)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | _ => (414258, 63718135, 22467406, 11627995379)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_267_84_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_76_34, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_76_34)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_80_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_80_39)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_76_34, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_76_34)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_76_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_80_39.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (311535, 43733795, 15271165, 7291566975)
  | 1 => (372960, 55895140, 19353920, 9960761020)
  | _ => (311535, 43733795, 15271165, 7291566975)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 8) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_244_76_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_261_80_39.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 23 8 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 23 8 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨267, 84, 38, 2350000, 351⟩
  | 1 => ⟨274, 91, 43, 2350000, 1567⟩
  | 2 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨267, 84, 38, 2350000, 351⟩
private def bonds : List AQInterval := [⟨0, 250, 3, 3129696, 3244628, 0, 0, 0⟩, ⟨1, 256, 3, 3244629, 4608001, 22355772236, 21355129564, 0⟩, ⟨2, 248, 2, 4608002, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_84_38, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_84_38)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_43)
  | 2 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_84_38, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_84_38)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_84_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_91_43.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (414258, 63718135, 22467406, 11627995379)
  | 1 => (494802, 78655192, 29116274, 14764067010)
  | 2 => (487784, 79655026, 27846962, 15450598174)
  | _ => (414258, 63718135, 22467406, 11627995379)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_267_84_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_91_43.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_76_34, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_76_34)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_83_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_83_39)
  | 2 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_80_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_80_39)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_76_34, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_76_34)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_76_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_83_39.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_80_39.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (310030, 43366575, 15195530, 7201965295)
  | 1 => (377100, 54690600, 20226380, 9367697100)
  | 2 => (371280, 55456660, 19264620, 9846317740)
  | _ => (310030, 43366575, 15195530, 7201965295)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 8) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_243_76_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_250_83_39.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_260_80_39.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3200 6950000 (466, 148, 74, 2350000) 24 8 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 24 8 4 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2350000, 1443⟩
  | 1 => ⟨255, 91, 41, 2350000, 1399⟩
  | 2 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨284, 88, 43, 2350000, 1443⟩
private def bonds : List AQInterval := [⟨0, 263, 3, 3260767, 4360742, 20810604556, 20144661815, 0⟩, ⟨1, 236, 2, 4360743, 6794437, 102179743300, 101834620037, 0⟩, ⟨2, 261, 2, 6794438, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_41)
  | 2 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_91_41.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (450891, 67356975, 26382230, 11808733545)
  | 2 => (487784, 79655026, 27846962, 15450598174)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_255_91_41.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_80_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_80_39)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_83_37, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_83_37)
  | 2 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_80_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_80_39)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_80_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_80_39)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_80_39.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_83_37.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_80_39.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (369600, 55019860, 19175320, 9732749740)
  | 1 => (338447, 45672485, 18031589, 7227424953)
  | 2 => (369600, 55019860, 19175320, 9732749740)
  | _ => (369600, 55019860, 19175320, 9732749740)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 8) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_259_80_39.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_230_83_37.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_259_80_39.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3200 6950000 (466, 148, 74, 2350000) 25 8 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 25 8 4 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p25

namespace p26
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2350000, 1935⟩
  | 1 => ⟨259, 90, 44, 2350000, 1386⟩
  | _ => ⟨284, 88, 43, 2350000, 1935⟩
private def bonds : List AQInterval := [⟨0, 263, 3, 3391838, 4540711, 19099874773, 18380320941, 0⟩, ⟨1, 241, 2, 4540712, 6950000, 96516235795, 96132047097, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_90_44, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_90_44)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_90_44.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (454725, 68745255, 26456985, 12224374995)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_259_90_44.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_80_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_80_39)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_82_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_82_40)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_80_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_80_39)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_80_39.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_82_40.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (367920, 54584740, 19086020, 9620053660)
  | 1 => (340259, 46356322, 18021837, 7421493066)
  | _ => (367920, 54584740, 19086020, 9620053660)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 26) (b.w - 8) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_258_80_39.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_233_82_40.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 26 8 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 26 8 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p26

namespace p27
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2350000, 1572⟩
  | 1 => ⟨259, 90, 44, 2350000, 1412⟩
  | _ => ⟨284, 88, 43, 2350000, 1572⟩
private def bonds : List AQInterval := [⟨0, 269, 3, 3522909, 4552999, 0, 0, 0⟩, ⟨1, 241, 2, 4553000, 6950000, 96234235795, 95913864511, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_90_44, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_90_44)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_90_44.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (454725, 68745255, 26456985, 12224374995)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_259_90_44.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_80_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_80_39)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_82_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_82_40)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_80_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_80_39)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_80_39.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_82_40.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (366240, 54151300, 18996720, 9508226140)
  | 1 => (338496, 45945543, 17925774, 7325781559)
  | _ => (366240, 54151300, 18996720, 9508226140)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 27) (b.w - 8) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_257_80_39.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_232_82_40.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 27 8 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 27 8 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p27

namespace p28
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 2350000, 1587⟩
  | 1 => ⟨274, 91, 43, 2350000, 1315⟩
  | _ => ⟨300, 93, 43, 2350000, 1587⟩
private def bonds : List AQInterval := [⟨0, 278, 3, 3653980, 4746270, 24051102414, 23465496681, 0⟩, ⟨1, 253, 2, 4746271, 6950000, 111748882339, 111399142693, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_91_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (494802, 78655192, 29116274, 14764067010)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_300_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_91_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_85_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_85_39)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_83_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_83_39)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_85_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_85_39)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_85_39.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_83_39.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (433340, 67844500, 23813520, 12608977640)
  | 1 => (369900, 52901400, 19829820, 8923071900)
  | _ => (433340, 67844500, 23813520, 12608977640)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 28) (b.w - 8) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_272_85_39.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_246_83_39.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 28 8 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 28 8 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p28

namespace p29
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 2350000, 1650⟩
  | 1 => ⟨300, 93, 43, 2350000, 1500⟩
  | _ => ⟨300, 93, 43, 2350000, 1650⟩
private def bonds : List AQInterval := [⟨0, 280, 3, 3785051, 4935983, 4555509091, 3783782813, 0⟩, ⟨1, 261, 2, 4935984, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_93_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (571098, 98518706, 34375264, 20185283404)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_300_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_300_93_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_85_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_85_39)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_85_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_85_39)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_85_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_85_39)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_85_39.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_85_39.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (431460, 67333140, 23707620, 12469887720)
  | 1 => (431460, 67333140, 23707620, 12469887720)
  | _ => (431460, 67333140, 23707620, 12469887720)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 29) (b.w - 8) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_271_85_39.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_271_85_39.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 29 8 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 29 8 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p29

namespace p30
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 2350000, 1500⟩
  | _ => ⟨300, 93, 43, 2350000, 1500⟩
private def bonds : List AQInterval := [⟨0, 288, 3, 3916122, 5018920, 0, 0, 0⟩, ⟨0, 262, 2, 5018921, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_93_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_300_93_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_85_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_85_39)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_85_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_85_39)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_85_39.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (429580, 66823660, 23601720, 12331818640)
  | _ => (429580, 66823660, 23601720, 12331818640)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 30) (b.w - 8) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_270_85_39.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 30 8 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 30 8 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p30

namespace p31
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 2350000, 1874⟩
  | 1 => ⟨305, 100, 47, 2350000, 1500⟩
  | _ => ⟨305, 100, 47, 2350000, 1874⟩
private def bonds : List AQInterval := [⟨0, 291, 3, 4047193, 5485069, 34750448306, 33942405528, 0⟩, ⟨1, 264, 2, 5485070, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_100_47)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_100_47)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_100_47.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_305_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_305_100_47.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_92_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_92_43)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_92_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_92_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_92_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_92_43)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_92_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_92_43.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (503800, 80201550, 29944090, 15061899050)
  | 1 => (503800, 80201550, 29944090, 15061899050)
  | _ => (503800, 80201550, 29944090, 15061899050)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 31) (b.w - 8) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_92_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_92_43.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 31 8 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 31 8 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 2350000, 1897⟩
  | 1 => ⟨305, 100, 47, 2350000, 1500⟩
  | _ => ⟨305, 100, 47, 2350000, 1897⟩
private def bonds : List AQInterval := [⟨0, 293, 3, 4178264, 5643662, 11845005892, 10922400677, 0⟩, ⟨1, 265, 2, 5643663, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_100_47)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_100_47)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_100_47.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_305_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_305_100_47.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_92_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_92_43)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_92_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_92_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_92_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_92_43)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_92_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_92_43.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (501600, 79598750, 29809780, 14896731850)
  | 1 => (501600, 79598750, 29809780, 14896731850)
  | _ => (501600, 79598750, 29809780, 14896731850)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 32) (b.w - 8) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_273_92_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_273_92_43.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 32 8 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 32 8 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p32

namespace p33
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 2350000, 1500⟩
  | _ => ⟨305, 100, 47, 2350000, 1500⟩
private def bonds : List AQInterval := [⟨0, 303, 3, 4309335, 5671573, 0, 0, 0⟩, ⟨0, 265, 2, 5671574, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_92_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_92_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_92_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_92_43)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_92_43.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (499400, 78998150, 29675470, 14732768050)
  | _ => (499400, 78998150, 29675470, 14732768050)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 33) (b.w - 8) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_272_92_43.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 33 8 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 33 8 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p33

namespace p34
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 2350000, 1500⟩
  | _ => ⟨305, 100, 47, 2350000, 1500⟩
private def bonds : List AQInterval := [⟨0, 303, 3, 4440406, 5507878, 0, 0, 0⟩, ⟨0, 266, 2, 5507879, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_92_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_92_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_92_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_92_43)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_92_43.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (497200, 78399750, 29541160, 14570003250)
  | _ => (497200, 78399750, 29541160, 14570003250)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 34) (b.w - 8) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_271_92_43.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 34 8 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 34 8 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p34

namespace p35
private def book : Nat → BankSpec
  | 0 => ⟨309, 101, 48, 2350000, 1223⟩
  | 1 => ⟨274, 91, 43, 2350000, 1220⟩
  | 2 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨309, 101, 48, 2350000, 1223⟩
private def bonds : List AQInterval := [⟨0, 296, 3, 4571477, 4926861, 0, 0, 0⟩, ⟨1, 252, 2, 4926862, 6572981, 90065444986, 89615945140, 0⟩, ⟨2, 259, 2, 6572982, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_101_48, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_101_48)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_43)
  | 2 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_101_48, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_101_48)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_101_48.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_91_43.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (686637, 122837022, 44896299, 25979821560)
  | 1 => (494802, 78655192, 29116274, 14764067010)
  | 2 => (487784, 79655026, 27846962, 15450598174)
  | _ => (686637, 122837022, 44896299, 25979821560)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_309_101_48.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_91_43.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_44, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_44)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_83_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_83_39)
  | 2 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_80_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_80_39)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_44, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_44)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_93_44.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_83_39.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_80_39.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (514125, 81964500, 30900870, 15400677000)
  | 1 => (357300, 49839600, 19135840, 8179004100)
  | 2 => (352800, 50744260, 18282320, 8644470940)
  | _ => (514125, 81964500, 30900870, 15400677000)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 35) (b.w - 8) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_93_44.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_239_83_39.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_249_80_39.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3200 6950000 (466, 148, 74, 2350000) 35 8 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 35 8 4 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p35

namespace p36
private def book : Nat → BankSpec
  | 0 => ⟨217, 80, 36, 2350000, 2297⟩
  | _ => ⟨217, 80, 36, 2350000, 2297⟩
private def bonds : List AQInterval := [⟨0, 216, 2, 4702548, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_80_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_80_36)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_80_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_80_36)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_80_36.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (296370, 37848225, 15217212, 5657636145)
  | _ => (296370, 37848225, 15217212, 5657636145)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_217_80_36.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_72_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_72_32)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_72_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_72_32)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_72_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (197538, 21276827, 9086220, 2665264327)
  | _ => (197538, 21276827, 9086220, 2665264327)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 36) (b.w - 8) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_181_72_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 36 8 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 36 8 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p36

namespace p37
private def book : Nat → BankSpec
  | 0 => ⟨223, 83, 38, 2350000, 2306⟩
  | _ => ⟨223, 83, 38, 2350000, 2306⟩
private def bonds : List AQInterval := [⟨0, 215, 2, 4833619, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_83_38, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_83_38)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_83_38, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_83_38)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_83_38.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (327405, 43027595, 17461470, 6612745295)
  | _ => (327405, 43027595, 17461470, 6612745295)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_223_83_38.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_75_34, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_75_34, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_75_34)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_75_34.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (219765, 24375785, 10543855, 3140199055)
  | _ => (219765, 24375785, 10543855, 3140199055)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 37) (b.w - 8) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_186_75_34.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 37 8 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 37 8 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p37

namespace p38
private def book : Nat → BankSpec
  | 0 => ⟨223, 83, 38, 2350000, 2306⟩
  | _ => ⟨223, 83, 38, 2350000, 2306⟩
private def bonds : List AQInterval := [⟨0, 218, 2, 4964690, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_83_38, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_83_38)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_83_38, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_83_38)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_83_38.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (327405, 43027595, 17461470, 6612745295)
  | _ => (327405, 43027595, 17461470, 6612745295)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_223_83_38.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_75_34, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_75_34, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_75_34)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_75_34.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (218295, 24102365, 10470880, 3089342935)
  | _ => (218295, 24102365, 10470880, 3089342935)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 38) (b.w - 8) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_185_75_34.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 38 8 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 38 8 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p38

namespace p39
private def book : Nat → BankSpec
  | 0 => ⟨274, 91, 42, 2350000, 1009⟩
  | 1 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨274, 91, 42, 2350000, 1009⟩
private def bonds : List AQInterval := [⟨0, 251, 2, 5095761, 6110148, 68179909514, 67852524503, 0⟩, ⟨1, 256, 2, 6110149, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_42)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_42)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_91_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (493425, 78435225, 28994427, 14722882875)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | _ => (493425, 78435225, 28994427, 14722882875)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_91_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_83_38, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_83_38)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_80_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_80_39)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_83_38, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_83_38)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_83_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_80_39.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (348933, 47968271, 18645354, 7746886979)
  | 1 => (346080, 49081060, 17925120, 8232820540)
  | _ => (348933, 47968271, 18645354, 7746886979)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 39) (b.w - 8) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_235_83_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_245_80_39.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 39 8 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 39 8 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p39

namespace p40
private def book : Nat → BankSpec
  | 0 => ⟨274, 91, 42, 2350000, 1171⟩
  | 1 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨274, 91, 42, 2350000, 1171⟩
private def bonds : List AQInterval := [⟨0, 254, 2, 5226832, 6592628, 57924505270, 57493325197, 0⟩, ⟨1, 259, 2, 6592629, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_42)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_42)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_91_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (493425, 78435225, 28994427, 14722882875)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | _ => (493425, 78435225, 28994427, 14722882875)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_91_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_83_38, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_83_38)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_80_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_80_39)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_83_38, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_83_38)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_83_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_80_39.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (347139, 47546681, 18546697, 7647813329)
  | 1 => (344400, 48669460, 17835820, 8131978540)
  | _ => (347139, 47546681, 18546697, 7647813329)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 40) (b.w - 8) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_234_83_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_244_80_39.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 40 8 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 40 8 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p40

namespace p41
private def book : Nat → BankSpec
  | 0 => ⟨274, 91, 42, 2350000, 1364⟩
  | 1 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨274, 91, 42, 2350000, 1364⟩
private def bonds : List AQInterval := [⟨0, 256, 2, 5357903, 6874759, 62255903356, 61760378974, 0⟩, ⟨1, 262, 2, 6874760, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_42)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_42)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_91_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (493425, 78435225, 28994427, 14722882875)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | _ => (493425, 78435225, 28994427, 14722882875)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_91_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_83_38, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_83_38)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_80_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_80_39)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_83_38, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_83_38)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_83_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_80_39.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (345345, 47126885, 18448040, 7549581065)
  | 1 => (342720, 48259540, 17746520, 8031958060)
  | _ => (345345, 47126885, 18448040, 7549581065)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 41) (b.w - 8) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_233_83_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_243_80_39.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 41 8 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 41 8 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p41

namespace p42
private def book : Nat → BankSpec
  | 0 => ⟨274, 91, 42, 2350000, 1333⟩
  | _ => ⟨274, 91, 42, 2350000, 1333⟩
private def bonds : List AQInterval := [⟨0, 257, 2, 5488974, 6950000, 47293101035, 46804206388, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_42)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_42)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_91_42.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (493425, 78435225, 28994427, 14722882875)
  | _ => (493425, 78435225, 28994427, 14722882875)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_91_42.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_83_38, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_83_38)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_83_38, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_83_38)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_83_38.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (343551, 46708883, 18349383, 7452186599)
  | _ => (343551, 46708883, 18349383, 7452186599)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 42) (b.w - 8) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_232_83_38.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 42 8 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 42 8 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p42

namespace p43
private def book : Nat → BankSpec
  | 0 => ⟨274, 91, 43, 2350000, 1244⟩
  | _ => ⟨274, 91, 43, 2350000, 1244⟩
private def bonds : List AQInterval := [⟨0, 258, 2, 5620045, 6950000, 33261253470, 32861794051, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_91_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (494802, 78655192, 29116274, 14764067010)
  | _ => (494802, 78655192, 29116274, 14764067010)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_91_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_83_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_83_39)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_83_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_83_39)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_83_39.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (342900, 46448400, 18342720, 7380300900)
  | _ => (342900, 46448400, 18342720, 7380300900)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 43) (b.w - 8) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_231_83_39.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 43 8 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 43 8 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p43

namespace p44
private def book : Nat → BankSpec
  | 0 => ⟨191, 71, 32, 2350000, 810⟩
  | _ => ⟨191, 71, 32, 2350000, 810⟩
private def bonds : List AQInterval := [⟨0, 162, 1, 5751116, 6950000, 28899887850, 28779062829, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_71_32.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (206580, 23247400, 9406804, 3060776620)
  | _ => (206580, 23247400, 9406804, 3060776620)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_191_71_32.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_63_28, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_63_28)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_63_28, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_63_28)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_63_28.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (121626, 10762248, 4875248, 1100612814)
  | _ => (121626, 10762248, 4875248, 1100612814)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 44) (b.w - 8) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_147_63_28.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 44 8 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 44 8 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p44

namespace p45
private def book : Nat → BankSpec
  | 0 => ⟨191, 71, 32, 2350000, 979⟩
  | _ => ⟨191, 71, 32, 2350000, 979⟩
private def bonds : List AQInterval := [⟨0, 160, 1, 5882187, 6950000, 23361038092, 23367663796, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_71_32.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (206580, 23247400, 9406804, 3060776620)
  | _ => (206580, 23247400, 9406804, 3060776620)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_191_71_32.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_63_28, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_63_28)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_63_28, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_63_28)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_63_28.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (120582, 10608780, 4831806, 1078053018)
  | _ => (120582, 10608780, 4831806, 1078053018)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 45) (b.w - 8) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_146_63_28.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 45 8 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 45 8 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p45

namespace p46
private def book : Nat → BankSpec
  | 0 => ⟨191, 71, 32, 2350000, 1024⟩
  | _ => ⟨191, 71, 32, 2350000, 1024⟩
private def bonds : List AQInterval := [⟨0, 160, 1, 6013258, 6950000, 9393825119, 9362326822, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_71_32.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (206580, 23247400, 9406804, 3060776620)
  | _ => (206580, 23247400, 9406804, 3060776620)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_191_71_32.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_63_28, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_63_28)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_63_28, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_63_28)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_63_28.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (119538, 10456356, 4788364, 1055799114)
  | _ => (119538, 10456356, 4788364, 1055799114)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 46) (b.w - 8) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_145_63_28.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 46 8 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 46 8 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p46

namespace p47
private def book : Nat → BankSpec
  | 0 => ⟨191, 71, 32, 2350000, 1131⟩
  | _ => ⟨191, 71, 32, 2350000, 1131⟩
private def bonds : List AQInterval := [⟨0, 159, 1, 6144329, 6950000, 6037112098, 6031142748, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_71_32.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (206580, 23247400, 9406804, 3060776620)
  | _ => (206580, 23247400, 9406804, 3060776620)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_191_71_32.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_63_28, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_63_28)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_63_28, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_63_28)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_63_28.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (118494, 10304976, 4744922, 1033849014)
  | _ => (118494, 10304976, 4744922, 1033849014)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 47) (b.w - 8) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_144_63_28.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 47 8 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 47 8 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p47

namespace p48
private def book : Nat → BankSpec
  | 0 => ⟨191, 71, 32, 2350000, 2262⟩
  | _ => ⟨191, 71, 32, 2350000, 2262⟩
private def bonds : List AQInterval := [⟨0, 159, 1, 6275400, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_71_32.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (206580, 23247400, 9406804, 3060776620)
  | _ => (206580, 23247400, 9406804, 3060776620)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_191_71_32.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_63_28, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_63_28)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_63_28, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_63_28)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_63_28.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (117450, 10154640, 4701480, 1012200630)
  | _ => (117450, 10154640, 4701480, 1012200630)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 48) (b.w - 8) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_143_63_28.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 48 8 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 48 8 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p48

namespace p49
private def book : Nat → BankSpec
  | 0 => ⟨191, 71, 32, 2350000, 2262⟩
  | _ => ⟨191, 71, 32, 2350000, 2262⟩
private def bonds : List AQInterval := [⟨0, 159, 1, 6406471, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_71_32.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (206580, 23247400, 9406804, 3060776620)
  | _ => (206580, 23247400, 9406804, 3060776620)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_191_71_32.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_63_28, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_63_28)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_63_28, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_63_28)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_63_28.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (116406, 10005348, 4658038, 990851874)
  | _ => (116406, 10005348, 4658038, 990851874)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 49) (b.w - 8) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_142_63_28.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 49 8 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 49 8 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p49

namespace p50
private def book : Nat → BankSpec
  | 0 => ⟨191, 71, 32, 2350000, 2262⟩
  | _ => ⟨191, 71, 32, 2350000, 2262⟩
private def bonds : List AQInterval := [⟨0, 159, 1, 6537542, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_71_32.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (206580, 23247400, 9406804, 3060776620)
  | _ => (206580, 23247400, 9406804, 3060776620)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_191_71_32.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_63_28, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_63_28)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_63_28, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_63_28)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_63_28.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (115362, 9857100, 4614596, 969800658)
  | _ => (115362, 9857100, 4614596, 969800658)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 50) (b.w - 8) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_141_63_28.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 50 8 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 50 8 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p50

theorem quote {m d : ℕ} (hl : 2901 ≤ m) (hh : m ≤ 3200)
    (hdl : 4 ≤ d) (hdh : d ≤ 50)
    (reg : ¬(4 = 1 ∧
      (8 = 2 ∧ d ≤ 11 ∨ 8 = 3 ∧ 5 ≤ d ∧ d ≤ 11))) :
    Quote true m d 8 4 (tierBankHi d 8 4) := by
  interval_cases d
  · obtain ⟨count, book, intervals, valid, checked⟩ := p4.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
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

end Koala7000.Anchor25QCert.UpperRegular7045R8H4

end BundlePiece2

section BundlePiece3

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.UpperRegular7045R9H1

namespace p8
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 2350000, 1500⟩
  | _ => ⟨300, 93, 43, 2350000, 1500⟩
private def bonds : List AQInterval := [⟨0, 253, 4, 1029359, 2297829, 58268093636, 56566911540, 0⟩, ⟨0, 235, 2, 2297830, 4387847, 275403788733, 274462946284, 0⟩, ⟨0, 246, 2, 4387848, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_93_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_300_93_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_84_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_84_42)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_84_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_84_42)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_84_42.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (464099, 77219787, 25344501, 15356142843)
  | _ => (464099, 77219787, 25344501, 15356142843)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 8) (b.w - 9) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_292_84_42.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 8 9 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 8 9 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p8

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 2350000, 1500⟩
  | _ => ⟨300, 93, 43, 2350000, 1500⟩
private def bonds : List AQInterval := [⟨0, 257, 4, 1160430, 2463691, 37903254551, 36306745745, 0⟩, ⟨0, 237, 2, 2463692, 4663755, 245429011690, 244743052596, 0⟩, ⟨0, 249, 2, 4663756, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_93_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_300_93_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_84_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_84_42)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_84_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_84_42)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_84_42.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (462250, 76679879, 25241258, 15198489707)
  | _ => (462250, 76679879, 25241258, 15198489707)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 9) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_291_84_42.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 9 9 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 9 9 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 2350000, 1500⟩
  | _ => ⟨300, 93, 43, 2350000, 1500⟩
private def bonds : List AQInterval := [⟨0, 261, 4, 1291501, 2600183, 21771582741, 20445467711, 0⟩, ⟨0, 239, 2, 2600184, 4787229, 242086235973, 241275647716, 0⟩, ⟨0, 250, 2, 4787230, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_93_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_300_93_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_84_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_84_42)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_84_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_84_42)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_84_42.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (460401, 76141820, 25138015, 15041914538)
  | _ => (460401, 76141820, 25138015, 15041914538)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 9) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_290_84_42.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 10 9 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 10 9 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 2350000, 1500⟩
  | _ => ⟨300, 93, 43, 2350000, 1500⟩
private def bonds : List AQInterval := [⟨0, 264, 4, 1422572, 2719780, 1984010345, 859992061, 0⟩, ⟨0, 240, 2, 2719781, 4820754, 236908262782, 236104603634, 0⟩, ⟨0, 250, 2, 4820755, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_93_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_300_93_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_84_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_84_42)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_84_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_84_42)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_84_42.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (458552, 75605610, 25034772, 14886413638)
  | _ => (458552, 75605610, 25034772, 14886413638)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 9) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_289_84_42.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 11 9 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 11 9 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 2350000, 2353⟩
  | _ => ⟨274, 79, 36, 2350000, 2353⟩
private def bonds : List AQInterval := [⟨0, 230, 3, 1553643, 3510527, 53815638737, 52855200959, 0⟩, ⟨0, 225, 2, 3510528, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_36.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_79_36.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_70_35, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_70_35)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_70_35, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_70_35)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_70_35.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (295488, 43740108, 13461840, 7786554300)
  | _ => (295488, 43740108, 13461840, 7786554300)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 9) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_262_70_35.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 12 9 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 12 9 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 2350000, 2353⟩
  | _ => ⟨274, 79, 36, 2350000, 2353⟩
private def bonds : List AQInterval := [⟨0, 234, 3, 1684714, 3740289, 41102730989, 40315575500, 0⟩, ⟨0, 225, 2, 3740290, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_36.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_79_36.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_70_35, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_70_35)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_70_35, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_70_35)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_70_35.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (294192, 43400556, 13401570, 7697591676)
  | _ => (294192, 43400556, 13401570, 7697591676)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 9) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_261_70_35.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 13 9 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 13 9 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 2350000, 2353⟩
  | _ => ⟨274, 79, 36, 2350000, 2353⟩
private def bonds : List AQInterval := [⟨0, 237, 3, 1815785, 3907827, 29247979975, 28494346815, 0⟩, ⟨0, 226, 2, 3907828, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_36.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_79_36.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_70_35, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_70_35)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_70_35, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_70_35)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_70_35.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (292896, 43062300, 13341300, 7609306860)
  | _ => (292896, 43062300, 13341300, 7609306860)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 9) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_260_70_35.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 14 9 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 14 9 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 2350000, 2353⟩
  | _ => ⟨274, 79, 36, 2350000, 2353⟩
private def bonds : List AQInterval := [⟨0, 239, 3, 1946856, 4041506, 16097364028, 15451805046, 0⟩, ⟨0, 227, 2, 4041507, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_36.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_79_36.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_70_35, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_70_35)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_70_35, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_70_35)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_70_35.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (291600, 42725340, 13281030, 7521697260)
  | _ => (291600, 42725340, 13281030, 7521697260)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 9) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_259_70_35.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 15 9 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 15 9 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 2350000, 2353⟩
  | _ => ⟨274, 79, 36, 2350000, 2353⟩
private def bonds : List AQInterval := [⟨0, 241, 3, 2077927, 4155339, 4474372084, 3860821396, 0⟩, ⟨0, 228, 2, 4155340, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_36.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_79_36.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_70_35, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_70_35)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_70_35, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_70_35)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_70_35.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (290304, 42389676, 13220760, 7434760284)
  | _ => (290304, 42389676, 13220760, 7434760284)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 9) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_258_70_35.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 16 9 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 16 9 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 2350000, 2353⟩
  | _ => ⟨274, 79, 36, 2350000, 2353⟩
private def bonds : List AQInterval := [⟨0, 245, 3, 2208998, 4212934, 3203115604, 2647604093, 0⟩, ⟨0, 229, 2, 4212935, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_36.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_79_36.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_70_35, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_70_35)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_70_35, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_70_35)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_70_35.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (289008, 42055308, 13160490, 7348493340)
  | _ => (289008, 42055308, 13160490, 7348493340)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 9) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_257_70_35.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 17 9 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 17 9 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 2350000, 2140⟩
  | 1 => ⟨274, 79, 36, 2350000, 2353⟩
  | _ => ⟨274, 79, 36, 2350000, 2140⟩
private def bonds : List AQInterval := [⟨0, 248, 3, 2340069, 4139361, 433451289, 0, 0⟩, ⟨1, 229, 2, 4139362, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_36.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_36.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | 1 => (383394, 59872956, 19610370, 11174625374)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_79_36.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_79_36.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_70_35, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_70_35)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_70_35, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_70_35)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_70_35, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_70_35)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_70_35.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_70_35.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (287712, 41722236, 13100220, 7262893836)
  | 1 => (287712, 41722236, 13100220, 7262893836)
  | _ => (287712, 41722236, 13100220, 7262893836)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 9) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_256_70_35.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_256_70_35.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 18 9 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 18 9 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2350000, 1572⟩
  | 1 => ⟨284, 88, 43, 2350000, 1439⟩
  | _ => ⟨284, 88, 43, 2350000, 1572⟩
private def bonds : List AQInterval := [⟨0, 254, 3, 2471140, 3789903, 38045701264, 37118357873, 0⟩, ⟨1, 245, 2, 3789904, 6321414, 79618881307, 79046303524, 0⟩, ⟨0, 256, 2, 6321415, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_42)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_42)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_42)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_42.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (371460, 56330720, 19053520, 10181019140)
  | 1 => (371460, 56330720, 19053520, 10181019140)
  | _ => (371460, 56330720, 19053520, 10181019140)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 9) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_265_79_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_265_79_42.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 19 9 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 19 9 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2350000, 2064⟩
  | 1 => ⟨239, 88, 40, 2350000, 1478⟩
  | 2 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨284, 88, 43, 2350000, 2064⟩
private def bonds : List AQInterval := [⟨0, 250, 3, 2602211, 3964107, 33115210550, 32418788802, 0⟩, ⟨1, 221, 2, 3964108, 6584266, 76271069676, 75977604977, 0⟩, ⟨2, 259, 2, 6584267, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_40)
  | 2 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_40.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (393764, 55376076, 22267756, 9114865144)
  | 2 => (487784, 79655026, 27846962, 15450598174)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_239_88_40.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_42)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_39)
  | 2 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_42)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_42)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_39.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_42.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (369820, 55896120, 18967420, 10065850140)
  | 1 => (296020, 38036520, 15092920, 5731379340)
  | 2 => (369820, 55896120, 18967420, 10065850140)
  | _ => (369820, 55896120, 18967420, 10065850140)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 9) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_264_79_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_219_79_39.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_264_79_42.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3200 6950000 (466, 148, 74, 2350000) 20 9 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 20 9 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2350000, 2057⟩
  | 1 => ⟨239, 88, 40, 2350000, 1578⟩
  | 2 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨284, 88, 43, 2350000, 2057⟩
private def bonds : List AQInterval := [⟨0, 252, 3, 2733282, 4103007, 16498366556, 15809157766, 0⟩, ⟨1, 223, 2, 4103008, 6764991, 80733712144, 80453900965, 0⟩, ⟨2, 261, 2, 6764992, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_40)
  | 2 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_40.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (393764, 55376076, 22267756, 9114865144)
  | 2 => (487784, 79655026, 27846962, 15450598174)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_239_88_40.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_42)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_39)
  | 2 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_42)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_42)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_39.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_42.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (368180, 55463160, 18881320, 9951548700)
  | 1 => (294380, 37677360, 15006820, 5652723300)
  | 2 => (368180, 55463160, 18881320, 9951548700)
  | _ => (368180, 55463160, 18881320, 9951548700)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 9) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_263_79_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_218_79_39.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_263_79_42.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3200 6950000 (466, 148, 74, 2350000) 21 9 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 21 9 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2350000, 1572⟩
  | 1 => ⟨239, 88, 40, 2350000, 1500⟩
  | _ => ⟨284, 88, 43, 2350000, 1572⟩
private def bonds : List AQInterval := [⟨0, 262, 3, 2864353, 4143038, 0, 0, 0⟩, ⟨1, 223, 2, 4143039, 6738654, 64427069676, 64154334816, 0⟩, ⟨0, 261, 2, 6738655, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_40)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_40.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (393764, 55376076, 22267756, 9114865144)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_239_88_40.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_42)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_39)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_42)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_39.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (366540, 55031840, 18795220, 9838111540)
  | 1 => (292740, 37319840, 14920720, 5574783940)
  | _ => (366540, 55031840, 18795220, 9838111540)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 9) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_262_79_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_217_79_39.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 22 9 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 22 9 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2350000, 760⟩
  | 1 => ⟨305, 100, 47, 2350000, 1546⟩
  | 2 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨284, 88, 43, 2350000, 760⟩
private def bonds : List AQInterval := [⟨0, 260, 3, 2995424, 3423568, 0, 0, 0⟩, ⟨1, 280, 3, 3423569, 4851009, 48871613497, 48067384198, 0⟩, ⟨2, 250, 2, 4851010, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_100_47)
  | 2 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_100_47.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (663552, 117216936, 42927440, 24474067704)
  | 2 => (487784, 79655026, 27846962, 15450598174)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_305_100_47.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_42)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_46, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_46)
  | 2 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_42)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_42)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_91_46.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_42.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (364900, 54602160, 18709120, 9725535380)
  | 1 => (513475, 83692101, 30286377, 16146859165)
  | 2 => (364900, 54602160, 18709120, 9725535380)
  | _ => (364900, 54602160, 18709120, 9725535380)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 9) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_261_79_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_282_91_46.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_261_79_42.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3200 6950000 (466, 148, 74, 2350000) 23 9 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 23 9 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 2350000, 1709⟩
  | 1 => ⟨269, 87, 43, 2350000, 1341⟩
  | 2 => ⟨300, 93, 43, 2350000, 1500⟩
  | _ => ⟨300, 93, 43, 2350000, 1709⟩
private def bonds : List AQInterval := [⟨0, 270, 3, 3126495, 4309872, 41880545748, 41071238257, 0⟩, ⟨1, 245, 2, 4309873, 6550253, 77302644530, 76893235164, 0⟩, ⟨2, 270, 2, 6550254, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_87_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_87_43)
  | 2 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_87_43.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_93_43.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (448470, 69746820, 25283280, 12838141470)
  | 2 => (571098, 98518706, 34375264, 20185283404)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_300_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_269_87_43.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_300_93_43.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_84_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_84_42)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_78_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_78_42)
  | 2 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_84_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_84_42)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_84_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_84_42)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_84_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_78_42.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_84_42.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (434515, 68803139, 23692613, 12960977827)
  | 1 => (331200, 46817200, 16742180, 7844505200)
  | 2 => (434515, 68803139, 23692613, 12960977827)
  | _ => (434515, 68803139, 23692613, 12960977827)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 9) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_276_84_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_245_78_42.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_276_84_42.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3200 6950000 (466, 148, 74, 2350000) 24 9 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 24 9 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 2350000, 1785⟩
  | 1 => ⟨274, 91, 43, 2350000, 1363⟩
  | 2 => ⟨300, 93, 43, 2350000, 1500⟩
  | _ => ⟨300, 93, 43, 2350000, 1785⟩
private def bonds : List AQInterval := [⟨0, 272, 3, 3257566, 4507492, 22911352414, 22198425525, 0⟩, ⟨1, 252, 2, 4507493, 6912686, 99644028147, 99153535377, 0⟩, ⟨2, 274, 2, 6912687, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_43)
  | 2 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_91_43.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_93_43.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (494802, 78655192, 29116274, 14764067010)
  | 2 => (571098, 98518706, 34375264, 20185283404)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_300_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_91_43.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_300_93_43.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_84_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_84_42)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_82_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_82_42)
  | 2 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_84_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_84_42)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_84_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_84_42)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_84_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_82_42.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_84_42.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (432666, 68292815, 23589370, 12820128403)
  | 1 => (368676, 53198859, 19575983, 9072401499)
  | 2 => (432666, 68292815, 23589370, 12820128403)
  | _ => (432666, 68292815, 23589370, 12820128403)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 9) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_275_84_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_249_82_42.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_275_84_42.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3200 6950000 (466, 148, 74, 2350000) 25 9 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 25 9 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p25

namespace p26
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 2350000, 2148⟩
  | 1 => ⟨284, 88, 43, 2350000, 1439⟩
  | _ => ⟨300, 93, 43, 2350000, 2148⟩
private def bonds : List AQInterval := [⟨0, 274, 3, 3388637, 4650619, 22972662198, 22130080807, 0⟩, ⟨1, 260, 2, 4650620, 6950000, 97034041674, 96536797381, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_300_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_84_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_84_42)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_42)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_84_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_84_42)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_84_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_42.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (430817, 67784340, 23486127, 12680297778)
  | 1 => (359980, 53322960, 18450820, 9392940100)
  | _ => (430817, 67784340, 23486127, 12680297778)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 26) (b.w - 9) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_84_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_258_79_42.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 26 9 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 26 9 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p26

namespace p27
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 2350000, 2082⟩
  | 1 => ⟨284, 88, 43, 2350000, 1386⟩
  | _ => ⟨300, 93, 43, 2350000, 2082⟩
private def bonds : List AQInterval := [⟨0, 276, 3, 3519708, 4692911, 6034357313, 5195300530, 0⟩, ⟨1, 260, 2, 4692912, 6950000, 81158938366, 80804573199, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_300_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_84_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_84_42)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_42)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_84_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_84_42)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_84_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_42.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (428968, 67277714, 23382884, 12541482254)
  | 1 => (358340, 52899840, 18364720, 9283775140)
  | _ => (428968, 67277714, 23382884, 12541482254)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 27) (b.w - 9) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_273_84_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_257_79_42.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 27 9 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 27 9 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p27

namespace p28
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 2350000, 1877⟩
  | 1 => ⟨305, 100, 47, 2350000, 1500⟩
  | _ => ⟨305, 100, 47, 2350000, 1877⟩
private def bonds : List AQInterval := [⟨0, 284, 3, 3650779, 5033843, 29218555892, 28327260957, 0⟩, ⟨1, 265, 2, 5033844, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_100_47)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_100_47)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_100_47.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_305_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_305_100_47.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_46, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_46)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_46, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_46)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_46, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_46)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_91_46.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_91_46.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (502665, 80665301, 29632372, 15299333545)
  | 1 => (502665, 80665301, 29632372, 15299333545)
  | _ => (502665, 80665301, 29632372, 15299333545)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 28) (b.w - 9) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_277_91_46.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_277_91_46.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 28 9 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 28 9 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p28

namespace p29
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 2350000, 1500⟩
  | _ => ⟨305, 100, 47, 2350000, 1500⟩
private def bonds : List AQInterval := [⟨0, 293, 3, 3781850, 5167699, 0, 0, 0⟩, ⟨0, 265, 2, 5167700, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_46, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_46)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_46, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_46)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_91_46.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (500503, 80066427, 29501571, 15133445447)
  | _ => (500503, 80066427, 29501571, 15133445447)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 29) (b.w - 9) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_276_91_46.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 29 9 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 29 9 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p29

namespace p30
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 2350000, 1500⟩
  | _ => ⟨305, 100, 47, 2350000, 1500⟩
private def bonds : List AQInterval := [⟨0, 297, 3, 3912921, 5197140, 0, 0, 0⟩, ⟨0, 266, 2, 5197141, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_46, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_46)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_46, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_46)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_91_46.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (498341, 79469715, 29370770, 14968752935)
  | _ => (498341, 79469715, 29370770, 14968752935)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 30) (b.w - 9) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_275_91_46.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 30 9 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 30 9 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p30

namespace p31
private def book : Nat → BankSpec
  | 0 => ⟨309, 101, 48, 2350000, 1373⟩
  | 1 => ⟨269, 87, 43, 2350000, 1484⟩
  | 2 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨309, 101, 48, 2350000, 1373⟩
private def bonds : List AQInterval := [⟨0, 289, 3, 4043992, 4590470, 0, 0, 0⟩, ⟨1, 246, 2, 4590471, 6576623, 63437648415, 63130272795, 0⟩, ⟨2, 259, 2, 6576624, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_101_48, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_101_48)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_87_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_87_43)
  | 2 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_101_48, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_101_48)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_101_48.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_87_43.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (686637, 122837022, 44896299, 25979821560)
  | 1 => (448470, 69746820, 25283280, 12838141470)
  | 2 => (487784, 79655026, 27846962, 15450598174)
  | _ => (686637, 122837022, 44896299, 25979821560)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_309_101_48.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_269_87_43.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_92_47, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_92_47)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_78_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_78_42)
  | 2 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_42)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_92_47, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_92_47)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_92_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_78_42.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_42.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (514697, 82974458, 30671213, 15799209800)
  | 1 => (320000, 44106800, 16161600, 7188543600)
  | 2 => (351780, 51223760, 18020320, 8855528500)
  | _ => (514697, 82974458, 30671213, 15799209800)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 31) (b.w - 9) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_278_92_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_238_78_42.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_253_79_42.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3200 6950000 (466, 148, 74, 2350000) 31 9 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 31 9 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨309, 101, 48, 2350000, 702⟩
  | 1 => ⟨217, 80, 36, 2350000, 2297⟩
  | 2 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨309, 101, 48, 2350000, 702⟩
private def bonds : List AQInterval := [⟨0, 294, 3, 4175063, 4360303, 0, 0, 0⟩, ⟨1, 210, 2, 4360304, 6925999, 0, 0, 0⟩, ⟨2, 263, 2, 6926000, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_101_48, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_101_48)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_80_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_80_36)
  | 2 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_101_48, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_101_48)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_101_48.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_80_36.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (686637, 122837022, 44896299, 25979821560)
  | 1 => (296370, 37848225, 15217212, 5657636145)
  | 2 => (487784, 79655026, 27846962, 15450598174)
  | _ => (686637, 122837022, 44896299, 25979821560)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_309_101_48.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_217_80_36.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_92_47, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_92_47)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_35, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_35)
  | 2 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_42)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_92_47, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_92_47)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_92_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_71_35.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_42.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (512488, 82360356, 30536088, 15628489444)
  | 1 => (200466, 21953580, 9159720, 2804698050)
  | 2 => (350140, 50808840, 17934220, 8750553740)
  | _ => (512488, 82360356, 30536088, 15628489444)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 32) (b.w - 9) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_277_92_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_185_71_35.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_252_79_42.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3200 6950000 (466, 148, 74, 2350000) 32 9 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 32 9 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p32

namespace p33
private def book : Nat → BankSpec
  | 0 => ⟨217, 80, 36, 2350000, 2269⟩
  | 1 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨217, 80, 36, 2350000, 2269⟩
private def bonds : List AQInterval := [⟨0, 208, 2, 4306134, 6830873, 0, 0, 0⟩, ⟨1, 262, 2, 6830874, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_80_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_80_36)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_80_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_80_36)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_80_36.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (296370, 37848225, 15217212, 5657636145)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | _ => (296370, 37848225, 15217212, 5657636145)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_217_80_36.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_35, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_35)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_42)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_35, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_35)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_71_35.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_42.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (199134, 21707160, 9096894, 2759110350)
  | 1 => (348500, 50395560, 17848120, 8646407180)
  | _ => (199134, 21707160, 9096894, 2759110350)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 33) (b.w - 9) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_184_71_35.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_251_79_42.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 33 9 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 33 9 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p33

namespace p34
private def book : Nat → BankSpec
  | 0 => ⟨217, 80, 36, 2350000, 2297⟩
  | 1 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨217, 80, 36, 2350000, 2297⟩
private def bonds : List AQInterval := [⟨0, 214, 2, 4437205, 6720532, 0, 0, 0⟩, ⟨1, 261, 2, 6720533, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_80_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_80_36)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_80_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_80_36)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_80_36.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (296370, 37848225, 15217212, 5657636145)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | _ => (296370, 37848225, 15217212, 5657636145)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_217_80_36.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_35, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_35)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_42)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_35, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_35)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_71_35.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_42.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (197802, 21462072, 9034068, 2714014158)
  | 1 => (346860, 49983920, 17762020, 8543085540)
  | _ => (197802, 21462072, 9034068, 2714014158)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 34) (b.w - 9) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_183_71_35.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_250_79_42.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 34 9 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 34 9 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p34

namespace p35
private def book : Nat → BankSpec
  | 0 => ⟨223, 83, 38, 2350000, 2306⟩
  | _ => ⟨223, 83, 38, 2350000, 2306⟩
private def bonds : List AQInterval := [⟨0, 217, 2, 4568276, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_83_38, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_83_38)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_83_38, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_83_38)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_83_38.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (327405, 43027595, 17461470, 6612745295)
  | _ => (327405, 43027595, 17461470, 6612745295)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_223_83_38.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_74_37, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_74_37)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_74_37, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_74_37)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_74_37.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (219488, 24518759, 10445174, 3187788479)
  | _ => (219488, 24518759, 10445174, 3187788479)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 35) (b.w - 9) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_188_74_37.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 35 9 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 35 9 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p35

namespace p36
private def book : Nat → BankSpec
  | 0 => ⟨223, 83, 38, 2350000, 2107⟩
  | 1 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨223, 83, 38, 2350000, 2107⟩
private def bonds : List AQInterval := [⟨0, 220, 2, 4699347, 6768931, 0, 0, 0⟩, ⟨1, 261, 2, 6768932, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_83_38, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_83_38)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_83_38, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_83_38)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_83_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (327405, 43027595, 17461470, 6612745295)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | _ => (327405, 43027595, 17461470, 6612745295)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_223_83_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_74_37, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_74_37)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_42)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_74_37, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_74_37)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_74_37.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_42.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (218044, 24247287, 10374171, 3136751743)
  | 1 => (343580, 49165560, 17589820, 8338903900)
  | _ => (218044, 24247287, 10374171, 3136751743)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 36) (b.w - 9) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_187_74_37.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_248_79_42.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 36 9 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 36 9 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p36

namespace p37
private def book : Nat → BankSpec
  | 0 => ⟨223, 83, 38, 2350000, 412⟩
  | 1 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨223, 83, 38, 2350000, 412⟩
private def bonds : List AQInterval := [⟨0, 220, 2, 4830418, 5173927, 0, 0, 0⟩, ⟨1, 258, 2, 5173928, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_83_38, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_83_38)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_83_38, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_83_38)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_83_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (327405, 43027595, 17461470, 6612745295)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | _ => (327405, 43027595, 17461470, 6612745295)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_223_83_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_74_37, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_74_37)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_42)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_74_37, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_74_37)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_74_37.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_42.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (216600, 23977259, 10303168, 3086256507)
  | 1 => (341940, 48758840, 17503720, 8238037340)
  | _ => (216600, 23977259, 10303168, 3086256507)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 37) (b.w - 9) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_186_74_37.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_247_79_42.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 37 9 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 37 9 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p37

namespace p38
private def book : Nat → BankSpec
  | 0 => ⟨223, 83, 38, 2350000, 306⟩
  | 1 => ⟨274, 91, 42, 2350000, 1181⟩
  | 2 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨223, 83, 38, 2350000, 306⟩
private def bonds : List AQInterval := [⟨0, 222, 2, 4961489, 5062340, 0, 0, 0⟩, ⟨1, 252, 2, 5062341, 6366605, 50775805270, 50383681955, 0⟩, ⟨2, 259, 2, 6366606, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_83_38, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_83_38)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_42)
  | 2 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_83_38, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_83_38)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_83_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_91_42.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (327405, 43027595, 17461470, 6612745295)
  | 1 => (493425, 78435225, 28994427, 14722882875)
  | 2 => (487784, 79655026, 27846962, 15450598174)
  | _ => (327405, 43027595, 17461470, 6612745295)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_223_83_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_91_42.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_74_37, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_74_37)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_82_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_82_41)
  | 2 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_42)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_74_37, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_74_37)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_74_37.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_82_41.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_42.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (215156, 23708675, 10232165, 3036299883)
  | 1 => (345744, 47626383, 18326098, 7717968783)
  | 2 => (340300, 48353760, 17417620, 8137982580)
  | _ => (215156, 23708675, 10232165, 3036299883)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 38) (b.w - 9) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_185_74_37.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_236_82_41.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_246_79_42.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3200 6950000 (466, 148, 74, 2350000) 38 9 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 38 9 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p38

namespace p39
private def book : Nat → BankSpec
  | 0 => ⟨274, 91, 42, 2350000, 1223⟩
  | 1 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨274, 91, 42, 2350000, 1223⟩
private def bonds : List AQInterval := [⟨0, 252, 2, 5092560, 6365961, 50529055270, 50203267822, 0⟩, ⟨1, 260, 2, 6365962, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_42)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_42)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_91_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (493425, 78435225, 28994427, 14722882875)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | _ => (493425, 78435225, 28994427, 14722882875)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_91_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_82_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_82_41)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_42)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_82_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_82_41)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_82_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_42.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (343980, 47210079, 18229953, 7619721039)
  | 1 => (338660, 47950320, 17331520, 8038736340)
  | _ => (343980, 47210079, 18229953, 7619721039)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 39) (b.w - 9) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_235_82_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_245_79_42.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 39 9 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 39 9 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p39

namespace p40
private def book : Nat → BankSpec
  | 0 => ⟨274, 91, 42, 2350000, 1324⟩
  | 1 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨274, 91, 42, 2350000, 1324⟩
private def bonds : List AQInterval := [⟨0, 254, 2, 5223631, 6673521, 38092855270, 37769655610, 0⟩, ⟨1, 261, 2, 6673522, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_42)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_42)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_91_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (493425, 78435225, 28994427, 14722882875)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | _ => (493425, 78435225, 28994427, 14722882875)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_91_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_82_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_82_41)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_42)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_82_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_82_41)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_82_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_42.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (342216, 46795539, 18133808, 7522304139)
  | 1 => (337020, 47548520, 17245420, 7940295340)
  | _ => (342216, 46795539, 18133808, 7522304139)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 40) (b.w - 9) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_234_82_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_244_79_42.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 40 9 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 40 9 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p40

namespace p41
private def book : Nat → BankSpec
  | 0 => ⟨274, 91, 42, 2350000, 1493⟩
  | 1 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨274, 91, 42, 2350000, 1493⟩
private def bonds : List AQInterval := [⟨0, 256, 2, 5354702, 6899537, 42123096810, 41729361165, 0⟩, ⟨1, 263, 2, 6899538, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_42)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_42)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_91_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (493425, 78435225, 28994427, 14722882875)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | _ => (493425, 78435225, 28994427, 14722882875)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_91_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_82_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_82_41)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_42)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_82_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_82_41)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_82_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_42.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (340452, 46382763, 18037663, 7425714555)
  | 1 => (335380, 47148360, 17159320, 7842656300)
  | _ => (340452, 46382763, 18037663, 7425714555)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 41) (b.w - 9) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_233_82_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_243_79_42.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 41 9 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 41 9 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p41

namespace p42
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2350000, 1505⟩
  | _ => ⟨284, 88, 43, 2350000, 1505⟩
private def bonds : List AQInterval := [⟨0, 264, 2, 5485773, 6950000, 25872854410, 25551777010, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_42)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_42)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_42.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (333740, 46749840, 17073220, 7745815940)
  | _ => (333740, 46749840, 17073220, 7745815940)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 42) (b.w - 9) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_242_79_42.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 42 9 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 42 9 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p42

namespace p43
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2350000, 1408⟩
  | _ => ⟨284, 88, 43, 2350000, 1408⟩
private def bonds : List AQInterval := [⟨0, 265, 2, 5616844, 6950000, 12341558437, 11929871935, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_42)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_42)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_42.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (332100, 46352960, 16987120, 7649770980)
  | _ => (332100, 46352960, 16987120, 7649770980)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 43) (b.w - 9) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_241_79_42.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 43 9 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 43 9 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p43

namespace p44
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 2350000, 1064⟩
  | _ => ⟨305, 100, 47, 2350000, 1064⟩
private def bonds : List AQInterval := [⟨0, 282, 2, 5747915, 6950000, 84756581950, 84202547687, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_46, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_46)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_46, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_46)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_91_46.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (468073, 71342757, 27539556, 12786172857)
  | _ => (468073, 71342757, 27539556, 12786172857)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 44) (b.w - 9) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_261_91_46.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 44 9 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 44 9 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p44

namespace p45
private def book : Nat → BankSpec
  | 0 => ⟨191, 71, 32, 2350000, 669⟩
  | _ => ⟨191, 71, 32, 2350000, 669⟩
private def bonds : List AQInterval := [⟨0, 165, 1, 5878986, 6950000, 24301315830, 24187238597, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_71_32.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (206580, 23247400, 9406804, 3060776620)
  | _ => (206580, 23247400, 9406804, 3060776620)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_191_71_32.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_62_31, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_62_31)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_62_31, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_62_31)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_62_31.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (118784, 10425088, 4715968, 1058207488)
  | _ => (118784, 10425088, 4715968, 1058207488)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 45) (b.w - 9) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_146_62_31.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 45 9 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 45 9 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p45

namespace p46
private def book : Nat → BankSpec
  | 0 => ⟨191, 71, 32, 2350000, 838⟩
  | _ => ⟨191, 71, 32, 2350000, 838⟩
private def bonds : List AQInterval := [⟨0, 163, 1, 6010057, 6950000, 18622023397, 18551700790, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_71_32.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (206580, 23247400, 9406804, 3060776620)
  | _ => (206580, 23247400, 9406804, 3060776620)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_191_71_32.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_62_31, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_62_31)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_62_31, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_62_31)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_62_31.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (117760, 10275584, 4673808, 1036379904)
  | _ => (117760, 10275584, 4673808, 1036379904)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 46) (b.w - 9) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_145_62_31.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 46 9 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 46 9 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p46

namespace p47
private def book : Nat → BankSpec
  | 0 => ⟨191, 71, 32, 2350000, 883⟩
  | _ => ⟨191, 71, 32, 2350000, 883⟩
private def bonds : List AQInterval := [⟨0, 163, 1, 6141128, 6950000, 6315521013, 6270203425, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_71_32.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (206580, 23247400, 9406804, 3060776620)
  | _ => (206580, 23247400, 9406804, 3060776620)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_191_71_32.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_62_31, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_62_31)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_62_31, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_62_31)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_62_31.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (116736, 10127104, 4631648, 1014850304)
  | _ => (116736, 10127104, 4631648, 1014850304)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 47) (b.w - 9) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_144_62_31.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 47 9 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 47 9 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p47

namespace p48
private def book : Nat → BankSpec
  | 0 => ⟨191, 71, 32, 2350000, 990⟩
  | _ => ⟨191, 71, 32, 2350000, 990⟩
private def bonds : List AQInterval := [⟨0, 162, 1, 6272199, 6950000, 3434039838, 3447688406, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_71_32.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (206580, 23247400, 9406804, 3060776620)
  | _ => (206580, 23247400, 9406804, 3060776620)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_191_71_32.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_62_31, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_62_31)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_62_31, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_62_31)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_62_31.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (115712, 9979648, 4589488, 993616640)
  | _ => (115712, 9979648, 4589488, 993616640)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 48) (b.w - 9) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_143_62_31.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 48 9 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 48 9 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p48

namespace p49
private def book : Nat → BankSpec
  | 0 => ⟨191, 71, 32, 2350000, 2262⟩
  | _ => ⟨191, 71, 32, 2350000, 2262⟩
private def bonds : List AQInterval := [⟨0, 162, 1, 6403270, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_71_32.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (206580, 23247400, 9406804, 3060776620)
  | _ => (206580, 23247400, 9406804, 3060776620)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_191_71_32.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_62_31, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_62_31)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_62_31, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_62_31)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_62_31.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (114688, 9833216, 4547328, 972676864)
  | _ => (114688, 9833216, 4547328, 972676864)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 49) (b.w - 9) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_142_62_31.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 49 9 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 49 9 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p49

namespace p50
private def book : Nat → BankSpec
  | 0 => ⟨191, 71, 32, 2350000, 2262⟩
  | _ => ⟨191, 71, 32, 2350000, 2262⟩
private def bonds : List AQInterval := [⟨0, 162, 1, 6534341, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_71_32.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (206580, 23247400, 9406804, 3060776620)
  | _ => (206580, 23247400, 9406804, 3060776620)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_191_71_32.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_62_31, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_62_31)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_62_31, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_62_31)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_62_31.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (113664, 9687808, 4505168, 952028928)
  | _ => (113664, 9687808, 4505168, 952028928)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 50) (b.w - 9) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_141_62_31.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 50 9 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 50 9 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p50

theorem quote {m d : ℕ} (hl : 2901 ≤ m) (hh : m ≤ 3200)
    (hdl : 8 ≤ d) (hdh : d ≤ 50)
    (reg : ¬(1 = 1 ∧
      (9 = 2 ∧ d ≤ 11 ∨ 9 = 3 ∧ 5 ≤ d ∧ d ≤ 11))) :
    Quote true m d 9 1 (tierBankHi d 9 1) := by
  interval_cases d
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

end Koala7000.Anchor25QCert.UpperRegular7045R9H1

end BundlePiece3

section BundlePiece4

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.UpperRegular7045R9H2

namespace p7
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 2350000, 1500⟩
  | _ => ⟨300, 93, 43, 2350000, 1500⟩
private def bonds : List AQInterval := [⟨0, 249, 4, 898288, 2098679, 81049886670, 78841112394, 0⟩, ⟨0, 253, 3, 2098680, 3789395, 87431683496, 86373680846, 0⟩, ⟨0, 244, 2, 3789396, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_93_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_300_93_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_84_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_84_41)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_84_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_84_41)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_84_41.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (465696, 77719334, 25426576, 15506473906)
  | _ => (465696, 77719334, 25426576, 15506473906)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 7) (b.w - 9) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_293_84_41.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 7 9 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 7 9 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p7

namespace p8
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 2350000, 1500⟩
  | _ => ⟨300, 93, 43, 2350000, 1500⟩
private def bonds : List AQInterval := [⟨0, 253, 4, 1029359, 2305845, 54001447025, 52301153060, 0⟩, ⟨0, 235, 2, 2305846, 4448342, 263790973390, 263096930617, 0⟩, ⟨0, 246, 2, 4448343, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_93_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_300_93_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_84_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_84_41)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_84_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_84_41)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_84_41.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (463848, 77177870, 25323417, 15347824954)
  | _ => (463848, 77177870, 25323417, 15347824954)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 8) (b.w - 9) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_292_84_41.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 8 9 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 8 9 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p8

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 2350000, 1500⟩
  | _ => ⟨300, 93, 43, 2350000, 1500⟩
private def bonds : List AQInterval := [⟨0, 257, 4, 1160430, 2470427, 33881931612, 32517383450, 0⟩, ⟨0, 238, 2, 2470428, 4703125, 254556944300, 253856412580, 0⟩, ⟨0, 249, 2, 4703126, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_93_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_300_93_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_84_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_84_41)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_84_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_84_41)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_84_41.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (462000, 76638254, 25220258, 15190257082)
  | _ => (462000, 76638254, 25220258, 15190257082)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 9) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_291_84_41.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 9 9 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 9 9 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 2350000, 1500⟩
  | _ => ⟨300, 93, 43, 2350000, 1500⟩
private def bonds : List AQInterval := [⟨0, 261, 4, 1291501, 2603240, 18433494897, 17108074685, 0⟩, ⟨0, 239, 2, 2603241, 4801080, 238049140002, 237371567775, 0⟩, ⟨0, 250, 2, 4801081, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_93_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_300_93_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_84_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_84_41)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_84_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_84_41)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_84_41.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (460152, 76100486, 25117099, 15033766594)
  | _ => (460152, 76100486, 25117099, 15033766594)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 9) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_290_84_41.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 10 9 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 10 9 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 2350000, 1500⟩
  | _ => ⟨300, 93, 43, 2350000, 1500⟩
private def bonds : List AQInterval := [⟨0, 265, 4, 1422572, 2710822, 5035127888, 3914015243, 0⟩, ⟨0, 240, 2, 2710823, 4773886, 243497176060, 242535286341, 0⟩, ⟨0, 250, 2, 4773887, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_93_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_300_93_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_84_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_84_41)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_84_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_84_41)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_84_41.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (458304, 75564566, 25013940, 14878349794)
  | _ => (458304, 75564566, 25013940, 14878349794)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 9) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_289_84_41.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 11 9 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 11 9 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 2350000, 2353⟩
  | _ => ⟨274, 79, 36, 2350000, 2353⟩
private def bonds : List AQInterval := [⟨0, 231, 3, 1553643, 3545278, 52906947577, 51944788010, 0⟩, ⟨0, 225, 2, 3545279, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_36.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_79_36.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_70_34, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_70_34)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_70_34, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_70_34)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_70_34.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (295260, 43706250, 13445880, 7780538710)
  | _ => (295260, 43706250, 13445880, 7780538710)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 9) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_262_70_34.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 12 9 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 12 9 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 2350000, 2353⟩
  | _ => ⟨274, 79, 36, 2350000, 2353⟩
private def bonds : List AQInterval := [⟨0, 235, 3, 1684714, 3752579, 41825092707, 40991622408, 0⟩, ⟨0, 226, 2, 3752580, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_36.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_79_36.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_70_34, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_70_34)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_70_34, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_70_34)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_70_34.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (293965, 43366960, 13385680, 7691644730)
  | _ => (293965, 43366960, 13385680, 7691644730)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 9) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_261_70_34.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 13 9 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 13 9 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 2350000, 2353⟩
  | _ => ⟨274, 79, 36, 2350000, 2353⟩
private def bonds : List AQInterval := [⟨0, 237, 3, 1815785, 3915863, 26521995324, 25860482991, 0⟩, ⟨0, 226, 2, 3915864, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_36.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_79_36.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_70_34, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_70_34)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_70_34, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_70_34)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_70_34.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (292670, 43028965, 13325480, 7603428035)
  | _ => (292670, 43028965, 13325480, 7603428035)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 9) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_260_70_34.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 14 9 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 14 9 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 2350000, 2353⟩
  | _ => ⟨274, 79, 36, 2350000, 2353⟩
private def bonds : List AQInterval := [⟨0, 240, 3, 1946856, 4046092, 17413743924, 16545212977, 0⟩, ⟨0, 227, 2, 4046093, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_36.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_79_36.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_70_34, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_70_34)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_70_34, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_70_34)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_70_34.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (291375, 42692265, 13265280, 7515886035)
  | _ => (291375, 42692265, 13265280, 7515886035)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 9) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_259_70_34.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 15 9 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 15 9 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 2350000, 2353⟩
  | _ => ⟨274, 79, 36, 2350000, 2353⟩
private def bonds : List AQInterval := [⟨0, 241, 3, 2077927, 4155155, 2396566460, 1836632415, 0⟩, ⟨0, 228, 2, 4155156, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_36.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_79_36.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_70_34, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_70_34)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_70_34, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_70_34)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_70_34.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (290080, 42356860, 13205080, 7429016140)
  | _ => (290080, 42356860, 13205080, 7429016140)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 9) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_258_70_34.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 16 9 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 16 9 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 2350000, 2353⟩
  | _ => ⟨274, 79, 36, 2350000, 2353⟩
private def bonds : List AQInterval := [⟨0, 245, 3, 2208998, 4211046, 1219839167, 664740645, 0⟩, ⟨0, 229, 2, 4211047, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_36.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_79_36.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_70_34, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_70_34)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_70_34, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_70_34)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_70_34.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (288785, 42022750, 13144880, 7342815760)
  | _ => (288785, 42022750, 13144880, 7342815760)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 9) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_257_70_34.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 17 9 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 17 9 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 2350000, 2353⟩
  | _ => ⟨274, 79, 36, 2350000, 2353⟩
private def bonds : List AQInterval := [⟨0, 246, 3, 2340069, 4023926, 0, 0, 0⟩, ⟨0, 229, 2, 4023927, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_36.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_79_36.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_70_34, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_70_34)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_70_34, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_70_34)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_70_34.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (287490, 41689935, 13084680, 7257282305)
  | _ => (287490, 41689935, 13084680, 7257282305)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 9) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_256_70_34.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 18 9 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 18 9 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2350000, 1572⟩
  | 1 => ⟨284, 88, 43, 2350000, 1439⟩
  | _ => ⟨284, 88, 43, 2350000, 1572⟩
private def bonds : List AQInterval := [⟨0, 254, 3, 2471140, 3789903, 38045701264, 37118357873, 0⟩, ⟨1, 245, 2, 3789904, 6321414, 79618881307, 79046303524, 0⟩, ⟨0, 256, 2, 6321415, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_41)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_41)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_41)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_41.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (371460, 56330720, 19053520, 10181019140)
  | 1 => (371460, 56330720, 19053520, 10181019140)
  | _ => (371460, 56330720, 19053520, 10181019140)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 9) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_265_79_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_265_79_41.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 19 9 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 19 9 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2350000, 2064⟩
  | 1 => ⟨239, 88, 40, 2350000, 1483⟩
  | 2 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨284, 88, 43, 2350000, 2064⟩
private def bonds : List AQInterval := [⟨0, 250, 3, 2602211, 3964107, 33115210550, 32418788802, 0⟩, ⟨1, 221, 2, 3964108, 6584266, 74656619676, 74381756199, 0⟩, ⟨2, 259, 2, 6584267, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_40)
  | 2 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_40.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (393764, 55376076, 22267756, 9114865144)
  | 2 => (487784, 79655026, 27846962, 15450598174)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_239_88_40.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_41)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_38, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_38)
  | 2 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_41)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_41)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_38.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_41.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (369820, 55896120, 18967420, 10065850140)
  | 1 => (295659, 37989861, 15064582, 5724368559)
  | 2 => (369820, 55896120, 18967420, 10065850140)
  | _ => (369820, 55896120, 18967420, 10065850140)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 9) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_264_79_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_219_79_38.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_264_79_41.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3200 6950000 (466, 148, 74, 2350000) 20 9 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 20 9 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2350000, 2057⟩
  | 1 => ⟨239, 88, 40, 2350000, 1582⟩
  | 2 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨284, 88, 43, 2350000, 2057⟩
private def bonds : List AQInterval := [⟨0, 252, 3, 2733282, 4103007, 16498366556, 15809157766, 0⟩, ⟨1, 223, 2, 4103008, 6764991, 79091062144, 78745134916, 0⟩, ⟨2, 261, 2, 6764992, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_40)
  | 2 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_40.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (393764, 55376076, 22267756, 9114865144)
  | 2 => (487784, 79655026, 27846962, 15450598174)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_239_88_40.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_41)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_38, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_38)
  | 2 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_41)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_41)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_38.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_41.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (368180, 55463160, 18881320, 9951548700)
  | 1 => (294021, 37631139, 14978639, 5645808441)
  | 2 => (368180, 55463160, 18881320, 9951548700)
  | _ => (368180, 55463160, 18881320, 9951548700)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 9) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_263_79_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_218_79_38.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_263_79_41.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3200 6950000 (466, 148, 74, 2350000) 21 9 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 21 9 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2350000, 1572⟩
  | 1 => ⟨239, 88, 40, 2350000, 1503⟩
  | _ => ⟨284, 88, 43, 2350000, 1572⟩
private def bonds : List AQInterval := [⟨0, 262, 3, 2864353, 4143038, 0, 0, 0⟩, ⟨1, 223, 2, 4143039, 6738654, 62826719676, 62454085167, 0⟩, ⟨0, 261, 2, 6738655, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_40)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_40.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (393764, 55376076, 22267756, 9114865144)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_239_88_40.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_41)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_38, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_38)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_41)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_38.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (366540, 55031840, 18795220, 9838111540)
  | 1 => (292383, 37274055, 14892696, 5567964129)
  | _ => (366540, 55031840, 18795220, 9838111540)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 9) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_262_79_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_217_79_38.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 22 9 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 22 9 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2350000, 760⟩
  | 1 => ⟨305, 100, 47, 2350000, 1546⟩
  | 2 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨284, 88, 43, 2350000, 760⟩
private def bonds : List AQInterval := [⟨0, 260, 3, 2995424, 3423568, 0, 0, 0⟩, ⟨1, 280, 3, 3423569, 4851009, 48871613497, 48067384198, 0⟩, ⟨2, 250, 2, 4851010, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_100_47)
  | 2 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_100_47.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (663552, 117216936, 42927440, 24474067704)
  | 2 => (487784, 79655026, 27846962, 15450598174)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_305_100_47.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_41)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_45, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_45)
  | 2 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_41)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_41)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_91_45.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_41.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (364900, 54602160, 18709120, 9725535380)
  | 1 => (513475, 83692101, 30286377, 16146859165)
  | 2 => (364900, 54602160, 18709120, 9725535380)
  | _ => (364900, 54602160, 18709120, 9725535380)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 9) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_261_79_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_282_91_45.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_261_79_41.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3200 6950000 (466, 148, 74, 2350000) 23 9 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 23 9 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 2350000, 1742⟩
  | 1 => ⟨269, 87, 43, 2350000, 1389⟩
  | 2 => ⟨300, 93, 43, 2350000, 1500⟩
  | _ => ⟨300, 93, 43, 2350000, 1742⟩
private def bonds : List AQInterval := [⟨0, 270, 3, 3126495, 4329811, 40390645748, 39602265273, 0⟩, ⟨1, 245, 2, 4329812, 6611132, 77302644530, 76935580392, 0⟩, ⟨2, 270, 2, 6611133, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_87_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_87_43)
  | 2 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_87_43.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_93_43.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (448470, 69746820, 25283280, 12838141470)
  | 2 => (571098, 98518706, 34375264, 20185283404)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_300_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_269_87_43.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_300_93_43.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_84_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_84_41)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_78_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_78_41)
  | 2 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_84_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_84_41)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_84_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_84_41)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_84_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_78_41.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_84_41.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (434280, 68765774, 23672873, 12953955322)
  | 1 => (331200, 46817200, 16742180, 7844505200)
  | 2 => (434280, 68765774, 23672873, 12953955322)
  | _ => (434280, 68765774, 23672873, 12953955322)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 9) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_276_84_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_245_78_41.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_276_84_41.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3200 6950000 (466, 148, 74, 2350000) 24 9 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 24 9 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 2350000, 1801⟩
  | 1 => ⟨274, 91, 43, 2350000, 1379⟩
  | 2 => ⟨300, 93, 43, 2350000, 1500⟩
  | _ => ⟨300, 93, 43, 2350000, 1801⟩
private def bonds : List AQInterval := [⟨0, 272, 3, 3257566, 4513206, 21440252414, 20822947346, 0⟩, ⟨1, 252, 2, 4513207, 6932205, 99644028147, 99294757452, 0⟩, ⟨2, 274, 2, 6932206, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_43)
  | 2 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_91_43.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_93_43.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (494802, 78655192, 29116274, 14764067010)
  | 2 => (571098, 98518706, 34375264, 20185283404)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_300_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_91_43.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_300_93_43.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_84_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_84_41)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_82_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_82_41)
  | 2 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_84_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_84_41)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_84_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_84_41)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_84_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_82_41.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_84_41.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (432432, 68255726, 23569714, 12813182074)
  | 1 => (368676, 53198859, 19575983, 9072401499)
  | 2 => (432432, 68255726, 23569714, 12813182074)
  | _ => (432432, 68255726, 23569714, 12813182074)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 9) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_275_84_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_249_82_41.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_275_84_41.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3200 6950000 (466, 148, 74, 2350000) 25 9 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 25 9 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p25

namespace p26
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 2350000, 2147⟩
  | 1 => ⟨284, 88, 43, 2350000, 1439⟩
  | _ => ⟨300, 93, 43, 2350000, 2147⟩
private def bonds : List AQInterval := [⟨0, 274, 3, 3388637, 4649539, 20788825304, 19946698337, 0⟩, ⟨1, 260, 2, 4649540, 6950000, 97044930391, 96606376944, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_300_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_84_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_84_41)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_41)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_84_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_84_41)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_84_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_41.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (430584, 67747526, 23466555, 12673427074)
  | 1 => (359980, 53322960, 18450820, 9392940100)
  | _ => (430584, 67747526, 23466555, 12673427074)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 26) (b.w - 9) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_84_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_258_79_41.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 26 9 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 26 9 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p26

namespace p27
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 2350000, 2069⟩
  | 1 => ⟨284, 88, 43, 2350000, 1382⟩
  | _ => ⟨300, 93, 43, 2350000, 2069⟩
private def bonds : List AQInterval := [⟨0, 276, 3, 3519708, 4683676, 3850508975, 3011906618, 0⟩, ⟨1, 260, 2, 4683677, 6950000, 81158938366, 80695531086, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_300_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_84_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_84_41)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_41)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_84_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_84_41)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_84_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_41.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (428736, 67241174, 23363396, 12534686626)
  | 1 => (358340, 52899840, 18364720, 9283775140)
  | _ => (428736, 67241174, 23363396, 12534686626)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 27) (b.w - 9) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_273_84_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_257_79_41.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 27 9 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 27 9 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p27

namespace p28
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 2350000, 1877⟩
  | 1 => ⟨305, 100, 47, 2350000, 1500⟩
  | _ => ⟨305, 100, 47, 2350000, 1877⟩
private def bonds : List AQInterval := [⟨0, 284, 3, 3650779, 5033843, 29218555892, 28327260957, 0⟩, ⟨1, 265, 2, 5033844, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_100_47)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_100_47)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_100_47.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_305_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_305_100_47.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_45, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_45)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_45, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_45)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_45, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_45)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_91_45.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_91_45.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (502665, 80665301, 29632372, 15299333545)
  | 1 => (502665, 80665301, 29632372, 15299333545)
  | _ => (502665, 80665301, 29632372, 15299333545)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 28) (b.w - 9) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_277_91_45.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_277_91_45.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 28 9 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 28 9 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p28

namespace p29
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 2350000, 1500⟩
  | _ => ⟨305, 100, 47, 2350000, 1500⟩
private def bonds : List AQInterval := [⟨0, 293, 3, 3781850, 5167699, 0, 0, 0⟩, ⟨0, 265, 2, 5167700, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_45, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_45)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_45, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_45)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_91_45.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (500503, 80066427, 29501571, 15133445447)
  | _ => (500503, 80066427, 29501571, 15133445447)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 29) (b.w - 9) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_276_91_45.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 29 9 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 29 9 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p29

namespace p30
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 2350000, 1500⟩
  | _ => ⟨305, 100, 47, 2350000, 1500⟩
private def bonds : List AQInterval := [⟨0, 297, 3, 3912921, 5197140, 0, 0, 0⟩, ⟨0, 266, 2, 5197141, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_45, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_45)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_45, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_45)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_91_45.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (498341, 79469715, 29370770, 14968752935)
  | _ => (498341, 79469715, 29370770, 14968752935)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 30) (b.w - 9) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_275_91_45.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 30 9 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 30 9 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p30

namespace p31
private def book : Nat → BankSpec
  | 0 => ⟨309, 101, 48, 2350000, 1373⟩
  | 1 => ⟨269, 87, 43, 2350000, 1484⟩
  | 2 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨309, 101, 48, 2350000, 1373⟩
private def bonds : List AQInterval := [⟨0, 289, 3, 4043992, 4590470, 0, 0, 0⟩, ⟨1, 246, 2, 4590471, 6576623, 63437648415, 63130272795, 0⟩, ⟨2, 259, 2, 6576624, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_101_48, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_101_48)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_87_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_87_43)
  | 2 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_101_48, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_101_48)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_101_48.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_87_43.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (686637, 122837022, 44896299, 25979821560)
  | 1 => (448470, 69746820, 25283280, 12838141470)
  | 2 => (487784, 79655026, 27846962, 15450598174)
  | _ => (686637, 122837022, 44896299, 25979821560)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_309_101_48.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_269_87_43.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_92_46, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_92_46)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_78_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_78_41)
  | 2 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_41)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_92_46, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_92_46)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_92_46.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_78_41.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_41.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (514697, 82974458, 30671213, 15799209800)
  | 1 => (320000, 44106800, 16161600, 7188543600)
  | 2 => (351780, 51223760, 18020320, 8855528500)
  | _ => (514697, 82974458, 30671213, 15799209800)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 31) (b.w - 9) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_278_92_46.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_238_78_41.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_253_79_41.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3200 6950000 (466, 148, 74, 2350000) 31 9 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 31 9 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨309, 101, 48, 2350000, 702⟩
  | 1 => ⟨217, 80, 36, 2350000, 2297⟩
  | 2 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨309, 101, 48, 2350000, 702⟩
private def bonds : List AQInterval := [⟨0, 294, 3, 4175063, 4360303, 0, 0, 0⟩, ⟨1, 210, 2, 4360304, 6884069, 0, 0, 0⟩, ⟨2, 262, 2, 6884070, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_101_48, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_101_48)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_80_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_80_36)
  | 2 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_101_48, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_101_48)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_101_48.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_80_36.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (686637, 122837022, 44896299, 25979821560)
  | 1 => (296370, 37848225, 15217212, 5657636145)
  | 2 => (487784, 79655026, 27846962, 15450598174)
  | _ => (686637, 122837022, 44896299, 25979821560)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_309_101_48.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_217_80_36.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_92_46, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_92_46)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_34, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_34)
  | 2 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_41)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_92_46, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_92_46)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_92_46.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_71_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_41.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (512488, 82360356, 30536088, 15628489444)
  | 1 => (200165, 21920395, 9138500, 2800471275)
  | 2 => (350140, 50808840, 17934220, 8750553740)
  | _ => (512488, 82360356, 30536088, 15628489444)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 32) (b.w - 9) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_277_92_46.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_185_71_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_252_79_41.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3200 6950000 (466, 148, 74, 2350000) 32 9 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 32 9 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p32

namespace p33
private def book : Nat → BankSpec
  | 0 => ⟨217, 80, 36, 2350000, 2297⟩
  | 1 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨217, 80, 36, 2350000, 2297⟩
private def bonds : List AQInterval := [⟨0, 211, 2, 4306134, 6776640, 0, 0, 0⟩, ⟨1, 261, 2, 6776641, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_80_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_80_36)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_80_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_80_36)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_80_36.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (296370, 37848225, 15217212, 5657636145)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | _ => (296370, 37848225, 15217212, 5657636145)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_217_80_36.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_34, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_34)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_41)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_34, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_34)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_71_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_41.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (198835, 21674345, 9075815, 2754952025)
  | 1 => (348500, 50395560, 17848120, 8646407180)
  | _ => (198835, 21674345, 9075815, 2754952025)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 33) (b.w - 9) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_184_71_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_251_79_41.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 33 9 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 33 9 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p33

namespace p34
private def book : Nat → BankSpec
  | 0 => ⟨217, 80, 36, 2350000, 2143⟩
  | 1 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨217, 80, 36, 2350000, 2143⟩
private def bonds : List AQInterval := [⟨0, 211, 2, 4437205, 6450583, 0, 0, 0⟩, ⟨1, 258, 2, 6450584, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_80_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_80_36)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_80_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_80_36)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_80_36.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (296370, 37848225, 15217212, 5657636145)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | _ => (296370, 37848225, 15217212, 5657636145)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_217_80_36.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_34, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_34)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_41)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_34, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_34)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_71_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_41.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (197505, 21429625, 9013130, 2709923545)
  | 1 => (346860, 49983920, 17762020, 8543085540)
  | _ => (197505, 21429625, 9013130, 2709923545)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 34) (b.w - 9) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_183_71_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_250_79_41.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 34 9 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 34 9 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p34

namespace p35
private def book : Nat → BankSpec
  | 0 => ⟨223, 83, 38, 2350000, 2306⟩
  | _ => ⟨223, 83, 38, 2350000, 2306⟩
private def bonds : List AQInterval := [⟨0, 218, 2, 4568276, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_83_38, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_83_38)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_83_38, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_83_38)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_83_38.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (327405, 43027595, 17461470, 6612745295)
  | _ => (327405, 43027595, 17461470, 6612745295)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_223_83_38.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_74_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_74_36)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_74_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_74_36)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_74_36.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (219336, 24501659, 10433926, 3185572091)
  | _ => (219336, 24501659, 10433926, 3185572091)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 35) (b.w - 9) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_188_74_36.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 35 9 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 35 9 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p35

namespace p36
private def book : Nat → BankSpec
  | 0 => ⟨239, 82, 37, 2350000, 1602⟩
  | 1 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨239, 82, 37, 2350000, 1602⟩
private def bonds : List AQInterval := [⟨0, 223, 2, 4699347, 6294696, 0, 0, 0⟩, ⟨1, 257, 2, 6294697, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_82_37, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_82_37)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_82_37, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_82_37)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_82_37.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (347852, 48440139, 18360251, 7944820379)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | _ => (347852, 48440139, 18360251, 7944820379)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_239_82_37.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_73_35, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_73_35)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_41)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_73_35, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_73_35)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_73_35.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_41.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (235170, 27996930, 11068350, 3910308480)
  | 1 => (343580, 49165560, 17589820, 8338903900)
  | _ => (235170, 27996930, 11068350, 3910308480)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 36) (b.w - 9) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_203_73_35.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_248_79_41.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 36 9 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 36 9 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p36

namespace p37
private def book : Nat → BankSpec
  | 0 => ⟨223, 83, 38, 2350000, 424⟩
  | 1 => ⟨284, 88, 43, 2350000, 1511⟩
  | _ => ⟨223, 83, 38, 2350000, 424⟩
private def bonds : List AQInterval := [⟨0, 219, 2, 4830418, 5128413, 0, 0, 0⟩, ⟨1, 262, 2, 5128414, 6950000, 53365496374, 53034768559, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_83_38, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_83_38)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_83_38, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_83_38)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_83_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (327405, 43027595, 17461470, 6612745295)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | _ => (327405, 43027595, 17461470, 6612745295)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_223_83_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_74_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_74_36)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_41)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_74_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_74_36)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_74_36.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_41.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (216450, 23960534, 10292068, 3084110432)
  | 1 => (341940, 48758840, 17503720, 8238037340)
  | _ => (216450, 23960534, 10292068, 3084110432)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 37) (b.w - 9) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_186_74_36.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_247_79_41.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 37 9 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 37 9 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p37

namespace p38
private def book : Nat → BankSpec
  | 0 => ⟨223, 83, 38, 2350000, 306⟩
  | 1 => ⟨274, 91, 42, 2350000, 1179⟩
  | 2 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨223, 83, 38, 2350000, 306⟩
private def bonds : List AQInterval := [⟨0, 222, 2, 4961489, 5041502, 0, 0, 0⟩, ⟨1, 251, 2, 5041503, 6300109, 47645609514, 47322497385, 0⟩, ⟨2, 259, 2, 6300110, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_83_38, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_83_38)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_42)
  | 2 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_83_38, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_83_38)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_83_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_91_42.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (327405, 43027595, 17461470, 6612745295)
  | 1 => (493425, 78435225, 28994427, 14722882875)
  | 2 => (487784, 79655026, 27846962, 15450598174)
  | _ => (327405, 43027595, 17461470, 6612745295)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_223_83_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_91_42.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_74_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_74_36)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_82_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_82_40)
  | 2 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_41)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_74_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_74_36)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_74_36.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_82_40.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_41.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (215007, 23692136, 10221139, 3034188404)
  | 1 => (345548, 47599237, 18310026, 7713581617)
  | 2 => (340300, 48353760, 17417620, 8137982580)
  | _ => (215007, 23692136, 10221139, 3034188404)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 38) (b.w - 9) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_185_74_36.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_236_82_40.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_246_79_41.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3200 6950000 (466, 148, 74, 2350000) 38 9 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 38 9 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p38

namespace p39
private def book : Nat → BankSpec
  | 0 => ⟨274, 91, 42, 2350000, 1237⟩
  | 1 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨274, 91, 42, 2350000, 1237⟩
private def bonds : List AQInterval := [⟨0, 252, 2, 5092560, 6382337, 49640755270, 49210214124, 0⟩, ⟨1, 260, 2, 6382338, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_42)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_42)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_91_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (493425, 78435225, 28994427, 14722882875)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | _ => (493425, 78435225, 28994427, 14722882875)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_91_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_82_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_82_40)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_41)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_82_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_82_40)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_82_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_41.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (343785, 47183169, 18213963, 7615389569)
  | 1 => (338660, 47950320, 17331520, 8038736340)
  | _ => (343785, 47183169, 18213963, 7615389569)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 39) (b.w - 9) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_235_82_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_245_79_41.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 39 9 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 39 9 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p39

namespace p40
private def book : Nat → BankSpec
  | 0 => ⟨274, 91, 42, 2350000, 1289⟩
  | 1 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨274, 91, 42, 2350000, 1289⟩
private def bonds : List AQInterval := [⟨0, 255, 2, 5223631, 6685756, 39406501035, 39054059617, 0⟩, ⟨1, 261, 2, 6685757, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_42)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_42)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_91_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (493425, 78435225, 28994427, 14722882875)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | _ => (493425, 78435225, 28994427, 14722882875)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_91_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_82_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_82_40)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_41)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_82_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_82_40)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_82_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_41.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (342022, 46768864, 18117900, 7518027894)
  | 1 => (337020, 47548520, 17245420, 7940295340)
  | _ => (342022, 46768864, 18117900, 7518027894)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 40) (b.w - 9) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_234_82_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_244_79_41.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 40 9 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 40 9 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p40

namespace p41
private def book : Nat → BankSpec
  | 0 => ⟨274, 91, 42, 2350000, 1501⟩
  | 1 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨274, 91, 42, 2350000, 1501⟩
private def bonds : List AQInterval := [⟨0, 256, 2, 5354702, 6905647, 41227746810, 40739443003, 0⟩, ⟨1, 263, 2, 6905648, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_42)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_42)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_91_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (493425, 78435225, 28994427, 14722882875)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | _ => (493425, 78435225, 28994427, 14722882875)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_91_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_82_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_82_40)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_41)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_82_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_82_40)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_82_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_41.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (340259, 46356322, 18021837, 7421493066)
  | 1 => (335380, 47148360, 17159320, 7842656300)
  | _ => (340259, 46356322, 18021837, 7421493066)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 41) (b.w - 9) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_233_82_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_243_79_41.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 41 9 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 41 9 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p41

namespace p42
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2350000, 1505⟩
  | _ => ⟨284, 88, 43, 2350000, 1505⟩
private def bonds : List AQInterval := [⟨0, 264, 2, 5485773, 6950000, 25872854410, 25551777010, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_41)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_41)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_41.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (333740, 46749840, 17073220, 7745815940)
  | _ => (333740, 46749840, 17073220, 7745815940)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 42) (b.w - 9) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_242_79_41.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 42 9 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 42 9 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p42

namespace p43
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2350000, 1408⟩
  | _ => ⟨284, 88, 43, 2350000, 1408⟩
private def bonds : List AQInterval := [⟨0, 265, 2, 5616844, 6950000, 12341558437, 11929871935, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_41)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_41, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_41)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_41.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (332100, 46352960, 16987120, 7649770980)
  | _ => (332100, 46352960, 16987120, 7649770980)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 43) (b.w - 9) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_241_79_41.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 43 9 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 43 9 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p43

namespace p44
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 2350000, 1064⟩
  | _ => ⟨305, 100, 47, 2350000, 1064⟩
private def bonds : List AQInterval := [⟨0, 282, 2, 5747915, 6950000, 84756581950, 84202547687, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_45, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_45)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_45, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_45)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_91_45.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (468073, 71342757, 27539556, 12786172857)
  | _ => (468073, 71342757, 27539556, 12786172857)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 44) (b.w - 9) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_261_91_45.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 44 9 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 44 9 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p44

namespace p45
private def book : Nat → BankSpec
  | 0 => ⟨191, 71, 32, 2350000, 669⟩
  | _ => ⟨191, 71, 32, 2350000, 669⟩
private def bonds : List AQInterval := [⟨0, 165, 1, 5878986, 6950000, 23875878819, 23761890236, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_71_32.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (206580, 23247400, 9406804, 3060776620)
  | _ => (206580, 23247400, 9406804, 3060776620)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_191_71_32.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_62_30, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_62_30)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_62_30, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_62_30)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_62_30.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (118668, 10414822, 4708776, 1057168882)
  | _ => (118668, 10414822, 4708776, 1057168882)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 45) (b.w - 9) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_146_62_30.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 45 9 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 45 9 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p45

namespace p46
private def book : Nat → BankSpec
  | 0 => ⟨191, 71, 32, 2350000, 838⟩
  | _ => ⟨191, 71, 32, 2350000, 838⟩
private def bonds : List AQInterval := [⟨0, 163, 1, 6010057, 6950000, 18657244783, 18586915172, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_71_32.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (206580, 23247400, 9406804, 3060776620)
  | _ => (206580, 23247400, 9406804, 3060776620)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_191_71_32.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_62_30, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_62_30)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_62_30, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_62_30)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_62_30.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (117645, 10265464, 4666678, 1035362614)
  | _ => (117645, 10265464, 4666678, 1035362614)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 46) (b.w - 9) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_145_62_30.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 46 9 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 46 9 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p46

namespace p47
private def book : Nat → BankSpec
  | 0 => ⟨191, 71, 32, 2350000, 883⟩
  | _ => ⟨191, 71, 32, 2350000, 883⟩
private def bonds : List AQInterval := [⟨0, 163, 1, 6141128, 6950000, 6237084225, 6191783040, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_71_32.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (206580, 23247400, 9406804, 3060776620)
  | _ => (206580, 23247400, 9406804, 3060776620)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_191_71_32.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_62_30, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_62_30)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_62_30, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_62_30)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_62_30.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (116622, 10117129, 4624580, 1013854039)
  | _ => (116622, 10117129, 4624580, 1013854039)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 47) (b.w - 9) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_144_62_30.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 47 9 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 47 9 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p47

namespace p48
private def book : Nat → BankSpec
  | 0 => ⟨191, 71, 32, 2350000, 990⟩
  | _ => ⟨191, 71, 32, 2350000, 990⟩
private def bonds : List AQInterval := [⟨0, 162, 1, 6272199, 6950000, 3729315996, 3742903262, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_71_32.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (206580, 23247400, 9406804, 3060776620)
  | _ => (206580, 23247400, 9406804, 3060776620)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_191_71_32.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_62_30, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_62_30)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_62_30, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_62_30)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_62_30.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (115599, 9969817, 4582482, 992641111)
  | _ => (115599, 9969817, 4582482, 992641111)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 48) (b.w - 9) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_143_62_30.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 48 9 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 48 9 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p48

namespace p49
private def book : Nat → BankSpec
  | 0 => ⟨191, 71, 32, 2350000, 2262⟩
  | _ => ⟨191, 71, 32, 2350000, 2262⟩
private def bonds : List AQInterval := [⟨0, 162, 1, 6403270, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_71_32.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (206580, 23247400, 9406804, 3060776620)
  | _ => (206580, 23247400, 9406804, 3060776620)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_191_71_32.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_62_30, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_62_30)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_62_30, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_62_30)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_62_30.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (114576, 9823528, 4540384, 971721784)
  | _ => (114576, 9823528, 4540384, 971721784)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 49) (b.w - 9) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_142_62_30.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 49 9 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 49 9 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p49

namespace p50
private def book : Nat → BankSpec
  | 0 => ⟨191, 71, 32, 2350000, 2262⟩
  | _ => ⟨191, 71, 32, 2350000, 2262⟩
private def bonds : List AQInterval := [⟨0, 162, 1, 6534341, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_71_32.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (206580, 23247400, 9406804, 3060776620)
  | _ => (206580, 23247400, 9406804, 3060776620)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_191_71_32.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_62_30, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_62_30)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_62_30, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_62_30)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_62_30.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (113553, 9678262, 4498286, 951094012)
  | _ => (113553, 9678262, 4498286, 951094012)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 50) (b.w - 9) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_141_62_30.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 50 9 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 50 9 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p50

theorem quote {m d : ℕ} (hl : 2901 ≤ m) (hh : m ≤ 3200)
    (hdl : 7 ≤ d) (hdh : d ≤ 50)
    (reg : ¬(2 = 1 ∧
      (9 = 2 ∧ d ≤ 11 ∨ 9 = 3 ∧ 5 ≤ d ∧ d ≤ 11))) :
    Quote true m d 9 2 (tierBankHi d 9 2) := by
  interval_cases d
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

end Koala7000.Anchor25QCert.UpperRegular7045R9H2

end BundlePiece4

section BundlePiece5

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.UpperRegular7045R9H3

namespace p6
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 2350000, 1500⟩
  | _ => ⟨300, 93, 43, 2350000, 1500⟩
private def bonds : List AQInterval := [⟨0, 245, 4, 767217, 1889098, 99199298068, 96122009910, 0⟩, ⟨0, 249, 3, 1889099, 3481216, 121447740608, 120076841807, 0⟩, ⟨0, 243, 2, 3481217, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_93_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_300_93_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_84_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_84_40)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_84_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_84_40)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_84_40.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (466785, 78135135, 25466740, 15640737195)
  | _ => (466785, 78135135, 25466740, 15640737195)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 6) (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_294_84_40.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 6 9 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 6 9 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p6

namespace p7
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 2350000, 1500⟩
  | _ => ⟨300, 93, 43, 2350000, 1500⟩
private def bonds : List AQInterval := [⟨0, 250, 4, 898288, 2149302, 70548240922, 68344519565, 0⟩, ⟨0, 233, 2, 2149303, 4231835, 278898902486, 277901619504, 0⟩, ⟨0, 244, 2, 4231836, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_93_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_300_93_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_84_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_84_40)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_84_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_84_40)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_84_40.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (464940, 77592705, 25363830, 15481262775)
  | _ => (464940, 77592705, 25363830, 15481262775)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 7) (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_293_84_40.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 7 9 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 7 9 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p7

namespace p8
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 2350000, 1500⟩
  | _ => ⟨300, 93, 43, 2350000, 1500⟩
private def bonds : List AQInterval := [⟨0, 254, 4, 1029359, 2332989, 47360359398, 45665313245, 0⟩, ⟨0, 236, 2, 2332990, 4597694, 250674879699, 249964644105, 0⟩, ⟨0, 248, 2, 4597695, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_93_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_300_93_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_84_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_84_40)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_84_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_84_40)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_84_40.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (463095, 77052120, 25260920, 15322871370)
  | _ => (463095, 77052120, 25260920, 15322871370)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 8) (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_292_84_40.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 8 9 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 8 9 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p8

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 2350000, 1500⟩
  | _ => ⟨300, 93, 43, 2350000, 1500⟩
private def bonds : List AQInterval := [⟨0, 257, 4, 1160430, 2481435, 23345547800, 21983192852, 0⟩, ⟨0, 238, 2, 2481436, 4759177, 240007084558, 239307020441, 0⟩, ⟨0, 250, 2, 4759178, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_93_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_300_93_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_84_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_84_40)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_84_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_84_40)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_84_40.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (461250, 76513380, 25158010, 15165559290)
  | _ => (461250, 76513380, 25158010, 15165559290)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_291_84_40.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 9 9 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 9 9 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 2350000, 1500⟩
  | _ => ⟨300, 93, 43, 2350000, 1500⟩
private def bonds : List AQInterval := [⟨0, 261, 4, 1291501, 2608952, 8836502281, 7714148614, 0⟩, ⟨0, 239, 2, 2608953, 4827478, 228597208618, 227920689400, 0⟩, ⟨0, 250, 2, 4827479, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_93_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_300_93_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_84_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_84_40)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_84_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_84_40)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_84_40.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (459405, 75976485, 25055100, 15009322845)
  | _ => (459405, 75976485, 25055100, 15009322845)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_290_84_40.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 10 9 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 10 9 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 2350000, 2353⟩
  | _ => ⟨274, 79, 36, 2350000, 2353⟩
private def bonds : List AQInterval := [⟨0, 228, 3, 1422572, 3368356, 59071001481, 57851030534, 0⟩, ⟨0, 224, 2, 3368357, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_36.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_79_36.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_70_33, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_70_33)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_70_33, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_70_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_70_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (295868, 43944473, 13458679, 7851858357)
  | _ => (295868, 43944473, 13458679, 7851858357)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_263_70_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 11 9 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 11 9 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 2350000, 2353⟩
  | _ => ⟨274, 79, 36, 2350000, 2353⟩
private def bonds : List AQInterval := [⟨0, 232, 3, 1553643, 3608355, 45607592082, 44645915438, 0⟩, ⟨0, 225, 2, 3608356, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_36.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_79_36.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_70_33, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_70_33)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_70_33, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_70_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_70_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (294576, 43604677, 13398686, 7762492009)
  | _ => (294576, 43604677, 13398686, 7762492009)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_262_70_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 12 9 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 12 9 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 2350000, 2353⟩
  | _ => ⟨274, 79, 36, 2350000, 2353⟩
private def bonds : List AQInterval := [⟨0, 235, 3, 1684714, 3785708, 33036116016, 32250471947, 0⟩, ⟨0, 226, 2, 3785709, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_36.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_79_36.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_70_33, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_70_33)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_70_33, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_70_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_70_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (293284, 43266173, 13338693, 7673803961)
  | _ => (293284, 43266173, 13338693, 7673803961)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_261_70_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 13 9 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 13 9 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 2350000, 2353⟩
  | _ => ⟨274, 79, 36, 2350000, 2353⟩
private def bonds : List AQInterval := [⟨0, 238, 3, 1815785, 3931448, 22787740886, 22129605967, 0⟩, ⟨0, 227, 2, 3931449, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_36.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_79_36.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_70_33, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_70_33)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_70_33, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_70_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_70_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (291992, 42928961, 13278700, 7585791629)
  | _ => (291992, 42928961, 13278700, 7585791629)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_260_70_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 14 9 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 14 9 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 2350000, 2353⟩
  | _ => ⟨274, 79, 36, 2350000, 2353⟩
private def bonds : List AQInterval := [⟨0, 240, 3, 1946856, 4056996, 10325948155, 9764930422, 0⟩, ⟨0, 228, 2, 4056997, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_36.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_79_36.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_70_33, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_70_33)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_70_33, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_70_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_70_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (290700, 42593041, 13218707, 7498452429)
  | _ => (290700, 42593041, 13218707, 7498452429)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_259_70_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 15 9 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 15 9 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 2350000, 2353⟩
  | _ => ⟨274, 79, 36, 2350000, 2353⟩
private def bonds : List AQInterval := [⟨0, 242, 3, 2077927, 4147170, 0, 0, 0⟩, ⟨0, 228, 2, 4147171, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_36.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_79_36.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_70_33, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_70_33)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_70_33, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_70_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_70_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (289408, 42258413, 13158714, 7411783777)
  | _ => (289408, 42258413, 13158714, 7411783777)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_258_70_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 16 9 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 16 9 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 2350000, 2140⟩
  | 1 => ⟨274, 79, 36, 2350000, 2353⟩
  | _ => ⟨274, 79, 36, 2350000, 2140⟩
private def bonds : List AQInterval := [⟨0, 246, 3, 2208998, 4145162, 81752229, 0, 0⟩, ⟨1, 229, 2, 4145163, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_36.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_36.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | 1 => (383394, 59872956, 19610370, 11174625374)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_79_36.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_79_36.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_70_33, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_70_33)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_70_33, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_70_33)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_70_33, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_70_33)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_70_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_70_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (288116, 41925077, 13098721, 7325783089)
  | 1 => (288116, 41925077, 13098721, 7325783089)
  | _ => (288116, 41925077, 13098721, 7325783089)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_257_70_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_257_70_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 17 9 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 17 9 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 2350000, 1300⟩
  | 1 => ⟨274, 79, 36, 2350000, 2353⟩
  | _ => ⟨274, 79, 36, 2350000, 1300⟩
private def bonds : List AQInterval := [⟨0, 242, 3, 2340069, 3177983, 0, 0, 0⟩, ⟨1, 224, 2, 3177984, 5880780, 79742306507, 78864373744, 0⟩, ⟨1, 243, 2, 5880781, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_36.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_36.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | 1 => (383394, 59872956, 19610370, 11174625374)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_79_36.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_79_36.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_70_33, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_70_33)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_70_33, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_70_33)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_70_33, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_70_33)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_70_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_70_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (286824, 41593033, 13038728, 7240447781)
  | 1 => (286824, 41593033, 13038728, 7240447781)
  | _ => (286824, 41593033, 13038728, 7240447781)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_256_70_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_256_70_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 18 9 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 18 9 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2350000, 1572⟩
  | 1 => ⟨284, 88, 43, 2350000, 1439⟩
  | _ => ⟨284, 88, 43, 2350000, 1572⟩
private def bonds : List AQInterval := [⟨0, 254, 3, 2471140, 3789903, 38045701264, 37118357873, 0⟩, ⟨1, 245, 2, 3789904, 6321414, 79618881307, 79046303524, 0⟩, ⟨0, 256, 2, 6321415, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_40)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_40)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_40)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_40.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (371460, 56330720, 19053520, 10181019140)
  | 1 => (371460, 56330720, 19053520, 10181019140)
  | _ => (371460, 56330720, 19053520, 10181019140)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_265_79_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_265_79_40.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 19 9 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 19 9 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2350000, 2064⟩
  | 1 => ⟨239, 88, 40, 2350000, 1491⟩
  | 2 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨284, 88, 43, 2350000, 2064⟩
private def bonds : List AQInterval := [⟨0, 250, 3, 2602211, 3964107, 33115210550, 32418788802, 0⟩, ⟨1, 221, 2, 3964108, 6584266, 71427719676, 71139124932, 0⟩, ⟨2, 259, 2, 6584267, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_40)
  | 2 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_40.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (393764, 55376076, 22267756, 9114865144)
  | 2 => (487784, 79655026, 27846962, 15450598174)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_239_88_40.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_40)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_37, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_37)
  | 2 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_40)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_40)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_37.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_40.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (369820, 55896120, 18967420, 10065850140)
  | 1 => (294937, 37896545, 15008632, 5710347153)
  | 2 => (369820, 55896120, 18967420, 10065850140)
  | _ => (369820, 55896120, 18967420, 10065850140)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_264_79_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_219_79_37.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_264_79_40.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3200 6950000 (466, 148, 74, 2350000) 20 9 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 20 9 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2350000, 2057⟩
  | 1 => ⟨239, 88, 40, 2350000, 1592⟩
  | 2 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨284, 88, 43, 2350000, 2057⟩
private def bonds : List AQInterval := [⟨0, 252, 3, 2733282, 4103007, 16498366556, 15809157766, 0⟩, ⟨1, 223, 2, 4103008, 6764991, 75805762144, 75526976398, 0⟩, ⟨2, 261, 2, 6764992, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_40)
  | 2 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_40.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (393764, 55376076, 22267756, 9114865144)
  | 2 => (487784, 79655026, 27846962, 15450598174)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_239_88_40.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_40)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_37, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_37)
  | 2 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_40)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_40)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_37.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_40.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (368180, 55463160, 18881320, 9951548700)
  | 1 => (293303, 37538699, 14922999, 5631978879)
  | 2 => (368180, 55463160, 18881320, 9951548700)
  | _ => (368180, 55463160, 18881320, 9951548700)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_263_79_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_218_79_37.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_263_79_40.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3200 6950000 (466, 148, 74, 2350000) 21 9 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 21 9 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2350000, 1572⟩
  | 1 => ⟨255, 80, 36, 2350000, 1531⟩
  | _ => ⟨284, 88, 43, 2350000, 1572⟩
private def bonds : List AQInterval := [⟨0, 262, 3, 2864353, 4143038, 0, 0, 0⟩, ⟨1, 235, 2, 4143039, 6738654, 49281355830, 49029451881, 0⟩, ⟨0, 261, 2, 6738655, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_80_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_80_36)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_80_36.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (359640, 52811580, 18566304, 9204077820)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_255_80_36.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_40)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_33, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_33)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_40)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_71_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (366540, 55031840, 18795220, 9838111540)
  | 1 => (263211, 35188283, 12092202, 5597759609)
  | _ => (366540, 55031840, 18795220, 9838111540)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_262_79_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_233_71_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 22 9 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 22 9 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 2350000, 1595⟩
  | 1 => ⟨305, 100, 47, 2350000, 1866⟩
  | 2 => ⟨300, 93, 43, 2350000, 1500⟩
  | _ => ⟨300, 93, 43, 2350000, 1595⟩
private def bonds : List AQInterval := [⟨0, 269, 3, 2995424, 4085540, 56358882453, 55554415465, 0⟩, ⟨1, 296, 3, 4085541, 6083023, 1725860696, 836561446, 0⟩, ⟨2, 264, 2, 6083024, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_100_47)
  | 2 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_100_47.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_93_43.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (663552, 117216936, 42927440, 24474067704)
  | 2 => (571098, 98518706, 34375264, 20185283404)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_300_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_305_100_47.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_300_93_43.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_84_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_84_40)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_44, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_44)
  | 2 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_84_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_84_40)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_84_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_84_40)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_84_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_91_44.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_84_40.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (435420, 69164745, 23717270, 13074452895)
  | 1 => (513000, 83614320, 30243390, 16131889800)
  | 2 => (435420, 69164745, 23717270, 13074452895)
  | _ => (435420, 69164745, 23717270, 13074452895)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_277_84_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_282_91_44.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_277_84_40.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3200 6950000 (466, 148, 74, 2350000) 23 9 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 23 9 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 2350000, 1840⟩
  | 1 => ⟨274, 91, 43, 2350000, 1395⟩
  | 2 => ⟨300, 93, 43, 2350000, 1500⟩
  | _ => ⟨300, 93, 43, 2350000, 1840⟩
private def bonds : List AQInterval := [⟨0, 270, 3, 3126495, 4387984, 35920945748, 35135884590, 0⟩, ⟨1, 250, 2, 4387985, 6768496, 111121428147, 110769769176, 0⟩, ⟨2, 272, 2, 6768497, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_43)
  | 2 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_91_43.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_93_43.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (494802, 78655192, 29116274, 14764067010)
  | 2 => (571098, 98518706, 34375264, 20185283404)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_300_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_91_43.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_300_93_43.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_84_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_84_40)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_82_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_82_40)
  | 2 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_84_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_84_40)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_84_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_84_40)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_84_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_82_40.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_84_40.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (433575, 68653680, 23614360, 12932887890)
  | 1 => (370230, 53609304, 19654908, 9177434014)
  | 2 => (433575, 68653680, 23614360, 12932887890)
  | _ => (433575, 68653680, 23614360, 12932887890)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_276_84_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_250_82_40.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_276_84_40.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3200 6950000 (466, 148, 74, 2350000) 24 9 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 24 9 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 2350000, 1852⟩
  | 1 => ⟨284, 88, 43, 2350000, 1428⟩
  | _ => ⟨300, 93, 43, 2350000, 1852⟩
private def bonds : List AQInterval := [⟨0, 272, 3, 3257566, 4535118, 17026952414, 16209825401, 0⟩, ⟨1, 259, 2, 4535119, 6950000, 94901734374, 94556495484, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_300_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_84_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_84_40)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_40)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_84_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_84_40)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_84_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_40.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (431730, 68144460, 23511450, 12792343170)
  | 1 => (361620, 53747720, 18536920, 9502952940)
  | _ => (431730, 68144460, 23511450, 12792343170)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_275_84_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_259_79_40.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 25 9 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 25 9 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p25

namespace p26
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 2350000, 2122⟩
  | 1 => ⟨284, 88, 43, 2350000, 1432⟩
  | _ => ⟨300, 93, 43, 2350000, 2122⟩
private def bonds : List AQInterval := [⟨0, 274, 3, 3388637, 4631502, 14211015659, 13370257436, 0⟩, ⟨1, 260, 2, 4631503, 6950000, 97041121282, 96543875515, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_300_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_84_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_84_40)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_40)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_84_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_84_40)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_84_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_40.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (429885, 67637085, 23408540, 12652815045)
  | 1 => (359980, 53322960, 18450820, 9392940100)
  | _ => (429885, 67637085, 23408540, 12652815045)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 26) (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_84_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_258_79_40.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 26 9 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 26 9 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p26

namespace p27
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 2350000, 1693⟩
  | 1 => ⟨274, 91, 43, 2350000, 1343⟩
  | 2 => ⟨300, 93, 43, 2350000, 1500⟩
  | _ => ⟨300, 93, 43, 2350000, 1693⟩
private def bonds : List AQInterval := [⟨0, 277, 3, 3519708, 4455842, 0, 0, 0⟩, ⟨1, 249, 2, 4455843, 6493010, 108259132339, 107910118858, 0⟩, ⟨2, 269, 2, 6493011, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_43)
  | 2 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_91_43.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_93_43.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (494802, 78655192, 29116274, 14764067010)
  | 2 => (571098, 98518706, 34375264, 20185283404)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_300_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_91_43.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_300_93_43.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_84_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_84_40)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_82_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_82_40)
  | 2 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_84_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_84_40)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_84_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_84_40)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_84_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_82_40.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_84_40.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (428040, 67131555, 23305630, 12514299825)
  | 1 => (364941, 52292343, 19366719, 8849507199)
  | 2 => (428040, 67131555, 23305630, 12514299825)
  | _ => (428040, 67131555, 23305630, 12514299825)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 27) (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_273_84_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_247_82_40.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_273_84_40.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3200 6950000 (466, 148, 74, 2350000) 27 9 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 27 9 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p27

namespace p28
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 2350000, 1894⟩
  | 1 => ⟨305, 100, 47, 2350000, 1500⟩
  | _ => ⟨305, 100, 47, 2350000, 1894⟩
private def bonds : List AQInterval := [⟨0, 284, 3, 3650779, 5034353, 26266955892, 25367353370, 0⟩, ⟨1, 265, 2, 5034354, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_100_47)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_100_47)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_100_47.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_305_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_305_100_47.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_44, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_44)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_44, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_44)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_44, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_44)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_91_44.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_91_44.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (502200, 80590320, 29590290, 15285148200)
  | 1 => (502200, 80590320, 29590290, 15285148200)
  | _ => (502200, 80590320, 29590290, 15285148200)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 28) (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_277_91_44.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_277_91_44.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 28 9 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 28 9 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p28

namespace p29
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 2350000, 1857⟩
  | 1 => ⟨305, 100, 47, 2350000, 1500⟩
  | _ => ⟨305, 100, 47, 2350000, 1857⟩
private def bonds : List AQInterval := [⟨0, 286, 3, 3781850, 5142612, 3984263497, 3251145402, 0⟩, ⟨1, 265, 2, 5142613, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_100_47)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_100_47)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_100_47.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_305_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_305_100_47.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_44, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_44)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_44, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_44)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_44, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_44)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_91_44.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_91_44.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (500040, 79992000, 29459670, 15119413560)
  | 1 => (500040, 79992000, 29459670, 15119413560)
  | _ => (500040, 79992000, 29459670, 15119413560)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 29) (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_276_91_44.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_276_91_44.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 29 9 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 29 9 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p29

namespace p30
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 2350000, 1500⟩
  | _ => ⟨305, 100, 47, 2350000, 1500⟩
private def bonds : List AQInterval := [⟨0, 297, 3, 3912921, 5131305, 0, 0, 0⟩, ⟨0, 266, 2, 5131306, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_44, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_44)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_44, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_44)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_91_44.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (497880, 79395840, 29329050, 14954873400)
  | _ => (497880, 79395840, 29329050, 14954873400)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 30) (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_275_91_44.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 30 9 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 30 9 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p30

namespace p31
private def book : Nat → BankSpec
  | 0 => ⟨309, 101, 48, 2350000, 1169⟩
  | 1 => ⟨239, 82, 37, 2350000, 1905⟩
  | 2 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨309, 101, 48, 2350000, 1169⟩
private def bonds : List AQInterval := [⟨0, 289, 3, 4043992, 4442323, 0, 0, 0⟩, ⟨1, 225, 2, 4442324, 6864090, 26730777244, 26444944877, 0⟩, ⟨2, 262, 2, 6864091, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_101_48, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_101_48)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_82_37, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_82_37)
  | 2 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_101_48, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_101_48)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_101_48.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_82_37.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (686637, 122837022, 44896299, 25979821560)
  | 1 => (347852, 48440139, 18360251, 7944820379)
  | 2 => (487784, 79655026, 27846962, 15450598174)
  | _ => (686637, 122837022, 44896299, 25979821560)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_309_101_48.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_239_82_37.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_92_45, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_92_45)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_73_34, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_73_34)
  | 2 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_40)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_92_45, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_92_45)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_92_45.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_73_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_40.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (514464, 82936712, 30649777, 15792040856)
  | 1 => (241500, 29358700, 11359250, 4196200400)
  | 2 => (351780, 51223760, 18020320, 8855528500)
  | _ => (514464, 82936712, 30649777, 15792040856)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 31) (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_278_92_45.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_208_73_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_253_79_40.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3200 6950000 (466, 148, 74, 2350000) 31 9 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 31 9 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨309, 101, 48, 2350000, 700⟩
  | 1 => ⟨217, 80, 36, 2350000, 2207⟩
  | 2 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨309, 101, 48, 2350000, 700⟩
private def bonds : List AQInterval := [⟨0, 293, 3, 4175063, 4312908, 0, 0, 0⟩, ⟨1, 208, 2, 4312909, 6790027, 0, 0, 0⟩, ⟨2, 261, 2, 6790028, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_101_48, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_101_48)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_80_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_80_36)
  | 2 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_101_48, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_101_48)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_101_48.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_80_36.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (686637, 122837022, 44896299, 25979821560)
  | 1 => (296370, 37848225, 15217212, 5657636145)
  | 2 => (487784, 79655026, 27846962, 15450598174)
  | _ => (686637, 122837022, 44896299, 25979821560)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_309_101_48.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_217_80_36.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_92_45, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_92_45)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_33, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_33)
  | 2 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_40)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_92_45, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_92_45)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_92_45.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_71_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_40.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (512256, 82322888, 30514744, 15621397784)
  | 1 => (199563, 21854027, 9096666, 2792017865)
  | 2 => (350140, 50808840, 17934220, 8750553740)
  | _ => (512256, 82322888, 30514744, 15621397784)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 32) (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_277_92_45.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_185_71_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_252_79_40.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3200 6950000 (466, 148, 74, 2350000) 32 9 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 32 9 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p32

namespace p33
private def book : Nat → BankSpec
  | 0 => ⟨217, 80, 36, 2350000, 2297⟩
  | 1 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨217, 80, 36, 2350000, 2297⟩
private def bonds : List AQInterval := [⟨0, 211, 2, 4306134, 6640627, 0, 0, 0⟩, ⟨1, 260, 2, 6640628, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_80_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_80_36)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_80_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_80_36)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_80_36.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (296370, 37848225, 15217212, 5657636145)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | _ => (296370, 37848225, 15217212, 5657636145)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_217_80_36.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_33, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_33)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_40)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_33, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_33)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_71_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_40.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (198237, 21608717, 9034259, 2746635515)
  | 1 => (348500, 50395560, 17848120, 8646407180)
  | _ => (198237, 21608717, 9034259, 2746635515)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 33) (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_184_71_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_251_79_40.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 33 9 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 33 9 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p33

namespace p34
private def book : Nat → BankSpec
  | 0 => ⟨223, 83, 38, 2350000, 2306⟩
  | _ => ⟨223, 83, 38, 2350000, 2306⟩
private def bonds : List AQInterval := [⟨0, 216, 2, 4437205, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_83_38, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_83_38)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_83_38, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_83_38)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_83_38.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (327405, 43027595, 17461470, 6612745295)
  | _ => (327405, 43027595, 17461470, 6612745295)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_223_83_38.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_74_35, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_74_35)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_74_35, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_74_35)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_74_35.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (220320, 24722520, 10471350, 3230361240)
  | _ => (220320, 24722520, 10471350, 3230361240)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 34) (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_189_74_35.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 34 9 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 34 9 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p34

namespace p35
private def book : Nat → BankSpec
  | 0 => ⟨223, 83, 38, 2350000, 2306⟩
  | _ => ⟨223, 83, 38, 2350000, 2306⟩
private def bonds : List AQInterval := [⟨0, 219, 2, 4568276, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_83_38, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_83_38)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_83_38, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_83_38)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_83_38.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (327405, 43027595, 17461470, 6612745295)
  | _ => (327405, 43027595, 17461470, 6612745295)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_223_83_38.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_74_35, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_74_35)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_74_35, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_74_35)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_74_35.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (218880, 24450360, 10400640, 3178923000)
  | _ => (218880, 24450360, 10400640, 3178923000)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 35) (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_188_74_35.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 35 9 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 35 9 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p35

namespace p36
private def book : Nat → BankSpec
  | 0 => ⟨223, 83, 38, 2350000, 744⟩
  | 1 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨223, 83, 38, 2350000, 744⟩
private def bonds : List AQInterval := [⟨0, 219, 2, 4699347, 5391684, 0, 0, 0⟩, ⟨1, 257, 2, 5391685, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_83_38, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_83_38)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_83_38, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_83_38)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_83_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (327405, 43027595, 17461470, 6612745295)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | _ => (327405, 43027595, 17461470, 6612745295)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_223_83_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_74_35, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_74_35)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_40)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_74_35, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_74_35)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_74_35.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_40.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (217440, 24179640, 10329930, 3128027640)
  | 1 => (343580, 49165560, 17589820, 8338903900)
  | _ => (217440, 24179640, 10329930, 3128027640)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 36) (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_187_74_35.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_248_79_40.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 36 9 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 36 9 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p36

namespace p37
private def book : Nat → BankSpec
  | 0 => ⟨223, 83, 38, 2350000, 306⟩
  | 1 => ⟨274, 91, 43, 2350000, 1311⟩
  | 2 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨223, 83, 38, 2350000, 306⟩
private def bonds : List AQInterval := [⟨0, 220, 2, 4830418, 5031272, 0, 0, 0⟩, ⟨1, 254, 2, 5031273, 6707568, 50331644986, 49914042827, 0⟩, ⟨2, 260, 2, 6707569, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_83_38, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_83_38)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_43)
  | 2 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_83_38, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_83_38)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_83_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_91_43.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (327405, 43027595, 17461470, 6612745295)
  | 1 => (494802, 78655192, 29116274, 14764067010)
  | 2 => (487784, 79655026, 27846962, 15450598174)
  | _ => (327405, 43027595, 17461470, 6612745295)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_223_83_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_91_43.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_74_35, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_74_35)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_82_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_82_40)
  | 2 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_40)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_74_35, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_74_35)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_74_35.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_82_40.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_40.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (216000, 23910360, 10259220, 3077672280)
  | 1 => (347311, 48017068, 18406089, 7812607564)
  | 2 => (341940, 48758840, 17503720, 8238037340)
  | _ => (216000, 23910360, 10259220, 3077672280)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 37) (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_186_74_35.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_237_82_40.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_247_79_40.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3200 6950000 (466, 148, 74, 2350000) 37 9 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 37 9 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p37

namespace p38
private def book : Nat → BankSpec
  | 0 => ⟨269, 87, 43, 2350000, 1705⟩
  | 1 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨269, 87, 43, 2350000, 1705⟩
private def bonds : List AQInterval := [⟨0, 250, 2, 4961489, 6843572, 39796648415, 39413166305, 0⟩, ⟨1, 262, 2, 6843573, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_87_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_87_43)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_87_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_87_43)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_87_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (448470, 69746820, 25283280, 12838141470)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | _ => (448470, 69746820, 25283280, 12838141470)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_269_87_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_78_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_78_40)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_40)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_78_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_78_40)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_78_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_40.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (308800, 41474800, 15581020, 6569978800)
  | 1 => (340300, 48353760, 17417620, 8137982580)
  | _ => (308800, 41474800, 15581020, 6569978800)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 38) (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_231_78_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_246_79_40.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 38 9 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 38 9 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p38

namespace p39
private def book : Nat → BankSpec
  | 0 => ⟨274, 91, 42, 2350000, 1281⟩
  | 1 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨274, 91, 42, 2350000, 1281⟩
private def bonds : List AQInterval := [⟨0, 252, 2, 5092560, 6426489, 46975855270, 46650807190, 0⟩, ⟨1, 260, 2, 6426490, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_42)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_42)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_91_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (493425, 78435225, 28994427, 14722882875)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | _ => (493425, 78435225, 28994427, 14722882875)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_91_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_82_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_82_39)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_40)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_82_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_82_39)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_82_39.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_40.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (343200, 47102440, 18166580, 7602395240)
  | 1 => (338660, 47950320, 17331520, 8038736340)
  | _ => (343200, 47102440, 18166580, 7602395240)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 39) (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_235_82_39.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_245_79_40.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 39 9 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 39 9 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p39

namespace p40
private def book : Nat → BankSpec
  | 0 => ⟨274, 91, 42, 2350000, 1308⟩
  | 1 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨274, 91, 42, 2350000, 1308⟩
private def bonds : List AQInterval := [⟨0, 255, 2, 5223631, 6698940, 36741601035, 36252340908, 0⟩, ⟨1, 261, 2, 6698941, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_42)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_42)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_91_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (493425, 78435225, 28994427, 14722882875)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | _ => (493425, 78435225, 28994427, 14722882875)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_91_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_82_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_82_39)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_40)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_82_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_82_39)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_82_39.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_40.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (341440, 46688840, 18070760, 7505199240)
  | 1 => (337020, 47548520, 17245420, 7940295340)
  | _ => (341440, 46688840, 18070760, 7505199240)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 40) (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_234_82_39.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_244_79_40.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 40 9 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 40 9 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p40

namespace p41
private def book : Nat → BankSpec
  | 0 => ⟨274, 91, 42, 2350000, 1482⟩
  | 1 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨274, 91, 42, 2350000, 1482⟩
private def bonds : List AQInterval := [⟨0, 257, 2, 5354702, 6918751, 40642592595, 40236747736, 0⟩, ⟨1, 263, 2, 6918752, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_42)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_42)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_91_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (493425, 78435225, 28994427, 14722882875)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | _ => (493425, 78435225, 28994427, 14722882875)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_91_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_82_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_82_39)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_40)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_82_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_82_39)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_82_39.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_40.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (339680, 46277000, 17974940, 7408828680)
  | 1 => (335380, 47148360, 17159320, 7842656300)
  | _ => (339680, 46277000, 17974940, 7408828680)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 41) (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_233_82_39.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_243_79_40.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 41 9 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 41 9 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p41

namespace p42
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2350000, 1505⟩
  | _ => ⟨284, 88, 43, 2350000, 1505⟩
private def bonds : List AQInterval := [⟨0, 264, 2, 5485773, 6950000, 25872854410, 25551777010, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_40)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_40)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_40.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (333740, 46749840, 17073220, 7745815940)
  | _ => (333740, 46749840, 17073220, 7745815940)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 42) (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_242_79_40.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 42 9 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 42 9 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p42

namespace p43
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2350000, 1408⟩
  | _ => ⟨284, 88, 43, 2350000, 1408⟩
private def bonds : List AQInterval := [⟨0, 265, 2, 5616844, 6950000, 12341558437, 11929871935, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_40)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_40, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_40)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_40.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (332100, 46352960, 16987120, 7649770980)
  | _ => (332100, 46352960, 16987120, 7649770980)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 43) (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_241_79_40.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 43 9 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 43 9 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p43

namespace p44
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 2350000, 1068⟩
  | _ => ⟨305, 100, 47, 2350000, 1068⟩
private def bonds : List AQInterval := [⟨0, 282, 2, 5747915, 6950000, 82787638134, 82121457127, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_44, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_44)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_44, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_44)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_91_44.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (467640, 71276400, 27500370, 12774312360)
  | _ => (467640, 71276400, 27500370, 12774312360)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 44) (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_261_91_44.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 44 9 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 44 9 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p44

namespace p45
private def book : Nat → BankSpec
  | 0 => ⟨191, 71, 32, 2350000, 669⟩
  | _ => ⟨191, 71, 32, 2350000, 669⟩
private def bonds : List AQInterval := [⟨0, 165, 1, 5878986, 6950000, 22309405726, 22195743470, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_71_32.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (206580, 23247400, 9406804, 3060776620)
  | _ => (206580, 23247400, 9406804, 3060776620)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_191_71_32.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_62_29, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_62_29)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_62_29, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_62_29)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_62_29.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (118320, 10384025, 4687550, 1054053125)
  | _ => (118320, 10384025, 4687550, 1054053125)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 45) (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_146_62_29.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 45 9 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 45 9 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p45

namespace p46
private def book : Nat → BankSpec
  | 0 => ⟨191, 71, 32, 2350000, 838⟩
  | _ => ⟨191, 71, 32, 2350000, 838⟩
private def bonds : List AQInterval := [⟨0, 163, 1, 6010057, 6950000, 17912810855, 17842637123, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_71_32.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (206580, 23247400, 9406804, 3060776620)
  | _ => (206580, 23247400, 9406804, 3060776620)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_191_71_32.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_62_29, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_62_29)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_62_29, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_62_29)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_62_29.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (117300, 10235105, 4645635, 1032310805)
  | _ => (117300, 10235105, 4645635, 1032310805)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 46) (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_145_62_29.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 46 9 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 46 9 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p46

namespace p47
private def book : Nat → BankSpec
  | 0 => ⟨191, 71, 32, 2350000, 883⟩
  | _ => ⟨191, 71, 32, 2350000, 883⟩
private def bonds : List AQInterval := [⟨0, 163, 1, 6141128, 6950000, 5742171017, 5696973060, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_71_32.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (206580, 23247400, 9406804, 3060776620)
  | _ => (206580, 23247400, 9406804, 3060776620)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_191_71_32.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_62_29, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_62_29)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_62_29, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_62_29)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_62_29.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (116280, 10087205, 4603720, 1010865305)
  | _ => (116280, 10087205, 4603720, 1010865305)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 47) (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_144_62_29.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 47 9 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 47 9 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p47

namespace p48
private def book : Nat → BankSpec
  | 0 => ⟨191, 71, 32, 2350000, 990⟩
  | _ => ⟨191, 71, 32, 2350000, 990⟩
private def bonds : List AQInterval := [⟨0, 162, 1, 6272199, 6950000, 4268231340, 4281706888, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_71_32.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (206580, 23247400, 9406804, 3060776620)
  | _ => (206580, 23247400, 9406804, 3060776620)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_191_71_32.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_62_29, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_62_29)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_62_29, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_62_29)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_62_29.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (115260, 9940325, 4561805, 989714585)
  | _ => (115260, 9940325, 4561805, 989714585)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 48) (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_143_62_29.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 48 9 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 48 9 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p48

namespace p49
private def book : Nat → BankSpec
  | 0 => ⟨191, 71, 32, 2350000, 2262⟩
  | _ => ⟨191, 71, 32, 2350000, 2262⟩
private def bonds : List AQInterval := [⟨0, 162, 1, 6403270, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_71_32.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (206580, 23247400, 9406804, 3060776620)
  | _ => (206580, 23247400, 9406804, 3060776620)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_191_71_32.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_62_29, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_62_29)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_62_29, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_62_29)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_62_29.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (114240, 9794465, 4519890, 968856605)
  | _ => (114240, 9794465, 4519890, 968856605)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 49) (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_142_62_29.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 49 9 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 49 9 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p49

namespace p50
private def book : Nat → BankSpec
  | 0 => ⟨191, 71, 32, 2350000, 2262⟩
  | _ => ⟨191, 71, 32, 2350000, 2262⟩
private def bonds : List AQInterval := [⟨0, 162, 1, 6534341, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_71_32.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (206580, 23247400, 9406804, 3060776620)
  | _ => (206580, 23247400, 9406804, 3060776620)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_191_71_32.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_62_29, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_62_29)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_62_29, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_62_29)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_62_29.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (113220, 9649625, 4477975, 948289325)
  | _ => (113220, 9649625, 4477975, 948289325)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 50) (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_141_62_29.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 50 9 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 50 9 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p50

theorem quote {m d : ℕ} (hl : 2901 ≤ m) (hh : m ≤ 3200)
    (hdl : 6 ≤ d) (hdh : d ≤ 50)
    (reg : ¬(3 = 1 ∧
      (9 = 2 ∧ d ≤ 11 ∨ 9 = 3 ∧ 5 ≤ d ∧ d ≤ 11))) :
    Quote true m d 9 3 (tierBankHi d 9 3) := by
  interval_cases d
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

end Koala7000.Anchor25QCert.UpperRegular7045R9H3

end BundlePiece5

section BundlePiece6

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.UpperRegular7045R9H4

namespace p5
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 2350000, 2353⟩
  | _ => ⟨274, 79, 36, 2350000, 2353⟩
private def bonds : List AQInterval := [⟨0, 219, 4, 636146, 1045114, 0, 0, 0⟩, ⟨0, 215, 3, 1045115, 3008062, 70028634585, 68770322407, 0⟩, ⟨0, 218, 2, 3008063, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_36.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_79_36.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_70_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_70_32)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_70_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_70_32)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_70_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (302445, 45831786, 13738747, 8369891244)
  | _ => (302445, 45831786, 13738747, 8369891244)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 5) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_269_70_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 5 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 5 9 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p5

namespace p6
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 2350000, 1500⟩
  | _ => ⟨300, 93, 43, 2350000, 1500⟩
private def bonds : List AQInterval := [⟨0, 247, 4, 767217, 2031932, 74763281697, 73012336789, 0⟩, ⟨0, 233, 2, 2031933, 4268338, 282801477548, 282051156694, 0⟩, ⟨0, 244, 2, 4268339, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_93_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_300_93_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_84_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_84_39)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_84_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_84_39)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_84_39.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (465520, 77922620, 25363020, 15598286740)
  | _ => (465520, 77922620, 25363020, 15598286740)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 6) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_294_84_39.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 6 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 6 9 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p6

namespace p7
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 2350000, 1500⟩
  | _ => ⟨300, 93, 43, 2350000, 1500⟩
private def bonds : List AQInterval := [⟨0, 251, 4, 898288, 2215440, 51667553164, 50175726000, 0⟩, ⟨0, 236, 2, 2215441, 4606822, 258400631321, 257774677376, 0⟩, ⟨0, 248, 2, 4606823, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_93_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_300_93_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_84_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_84_39)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_84_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_84_39)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_84_39.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (463680, 77381660, 25260520, 15439244500)
  | _ => (463680, 77381660, 25260520, 15439244500)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 7) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_293_84_39.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 7 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 7 9 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p7

namespace p8
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 2350000, 1500⟩
  | _ => ⟨300, 93, 43, 2350000, 1500⟩
private def bonds : List AQInterval := [⟨0, 255, 4, 1029359, 2374198, 32512508903, 31151668304, 0⟩, ⟨0, 238, 2, 2374199, 4797633, 241991146238, 241369173119, 0⟩, ⟨0, 250, 2, 4797634, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_93_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_300_93_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_84_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_84_39)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_84_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_84_39)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_84_39.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (461840, 76842540, 25158020, 15281282340)
  | _ => (461840, 76842540, 25158020, 15281282340)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 8) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_292_84_39.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 8 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 8 9 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p8

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 2350000, 1500⟩
  | _ => ⟨300, 93, 43, 2350000, 1500⟩
private def bonds : List AQInterval := [⟨0, 258, 4, 1160430, 2502313, 11810645865, 10455195706, 0⟩, ⟨0, 239, 2, 2502314, 4864676, 230885125536, 230274634292, 0⟩, ⟨0, 251, 2, 4864677, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_93_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_300_93_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_84_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_84_39)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_84_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_84_39)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_84_39.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (460000, 76305260, 25055520, 15124396580)
  | _ => (460000, 76305260, 25055520, 15124396580)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_291_84_39.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 9 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 9 9 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 2350000, 2353⟩
  | _ => ⟨274, 79, 36, 2350000, 2353⟩
private def bonds : List AQInterval := [⟨0, 226, 3, 1291501, 3277994, 58147739665, 56706924298, 0⟩, ⟨0, 224, 2, 3277995, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_36.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_79_36.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_70_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_70_32)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_70_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_70_32)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_70_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (296010, 44113641, 13440482, 7911133659)
  | _ => (296010, 44113641, 13440482, 7911133659)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_264_70_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 10 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 10 9 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 2350000, 2353⟩
  | _ => ⟨274, 79, 36, 2350000, 2353⟩
private def bonds : List AQInterval := [⟨0, 230, 3, 1422572, 3527342, 43987879259, 42927940598, 0⟩, ⟨0, 225, 2, 3527343, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_36.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_79_36.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_70_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_70_32)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_70_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_70_32)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_70_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (294723, 43773873, 13380829, 7821434907)
  | _ => (294723, 43773873, 13380829, 7821434907)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_263_70_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 11 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 11 9 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 2350000, 2353⟩
  | _ => ⟨274, 79, 36, 2350000, 2353⟩
private def bonds : List AQInterval := [⟨0, 233, 3, 1553643, 3703227, 31582025923, 30644792012, 0⟩, ⟨0, 226, 2, 3703228, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_36.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_79_36.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_70_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_70_32)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_70_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_70_32)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_70_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (293436, 43435392, 13321176, 7732414404)
  | _ => (293436, 43435392, 13321176, 7732414404)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_262_70_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 12 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 12 9 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 2350000, 2353⟩
  | _ => ⟨274, 79, 36, 2350000, 2353⟩
private def bonds : List AQInterval := [⟨0, 235, 3, 1684714, 3841477, 18130384774, 17347843980, 0⟩, ⟨0, 227, 2, 3841478, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_36.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_79_36.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_70_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_70_32)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_70_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_70_32)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_70_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (292149, 43098198, 13261523, 7644069576)
  | _ => (292149, 43098198, 13261523, 7644069576)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_261_70_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 13 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 13 9 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 2350000, 2353⟩
  | _ => ⟨274, 79, 36, 2350000, 2353⟩
private def bonds : List AQInterval := [⟨0, 238, 3, 1815785, 3958123, 10295649947, 9640115817, 0⟩, ⟨0, 227, 2, 3958124, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_36.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_79_36.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_70_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_70_32)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_70_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_70_32)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_70_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (290862, 42762291, 13201870, 7556397849)
  | _ => (290862, 42762291, 13201870, 7556397849)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_260_70_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 14 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 14 9 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 2350000, 2353⟩
  | _ => ⟨274, 79, 36, 2350000, 2353⟩
private def bonds : List AQInterval := [⟨0, 241, 3, 1946856, 4056566, 3317199202, 2758552517, 0⟩, ⟨0, 228, 2, 4056567, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_36.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_79_36.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_70_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_70_32)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_70_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_70_32)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_70_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (289575, 42427671, 13142217, 7469396649)
  | _ => (289575, 42427671, 13142217, 7469396649)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_259_70_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 15 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 15 9 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 2350000, 2353⟩
  | _ => ⟨274, 79, 36, 2350000, 2353⟩
private def bonds : List AQInterval := [⟨0, 244, 3, 2077927, 4063589, 0, 0, 0⟩, ⟨0, 229, 2, 4063590, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_36.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_79_36.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_70_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_70_32)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_70_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_70_32)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_70_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (288288, 42094338, 13082564, 7383063402)
  | _ => (288288, 42094338, 13082564, 7383063402)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_258_70_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 16 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 16 9 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 2350000, 1857⟩
  | 1 => ⟨274, 79, 36, 2350000, 2137⟩
  | 2 => ⟨274, 79, 36, 2350000, 2353⟩
  | _ => ⟨274, 79, 36, 2350000, 1857⟩
private def bonds : List AQInterval := [⟨0, 239, 3, 2208998, 3415463, 0, 0, 0⟩, ⟨1, 233, 2, 3415464, 6899961, 45614311365, 45173983171, 0⟩, ⟨2, 255, 2, 6899962, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
  | 2 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_36)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_36.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_36.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_36.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | 1 => (383394, 59872956, 19610370, 11174625374)
  | 2 => (383394, 59872956, 19610370, 11174625374)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_79_36.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_79_36.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_79_36.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_70_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_70_32)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_70_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_70_32)
  | 2 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_70_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_70_32)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_70_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_70_32)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_70_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_70_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (287001, 41762292, 13022911, 7297395534)
  | 1 => (287001, 41762292, 13022911, 7297395534)
  | 2 => (287001, 41762292, 13022911, 7297395534)
  | _ => (287001, 41762292, 13022911, 7297395534)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_257_70_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_257_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_257_70_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3200 6950000 (466, 148, 74, 2350000) 17 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 17 9 4 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨267, 84, 38, 2350000, 2351⟩
  | 1 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨267, 84, 38, 2350000, 2351⟩
private def bonds : List AQInterval := [⟨0, 239, 3, 2340069, 4240138, 853023422, 31651221, 0⟩, ⟨1, 247, 2, 4240139, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_84_38, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_84_38)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_84_38, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_84_38)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_84_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (414258, 63718135, 22467406, 11627995379)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | _ => (414258, 63718135, 22467406, 11627995379)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_267_84_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_75_34, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_75_34)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_39)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_75_34, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_75_34)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_39.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (312375, 44564765, 15141280, 7572019735)
  | 1 => (373100, 56766960, 19139620, 10297058980)
  | _ => (312375, 44564765, 15141280, 7572019735)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_249_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_266_79_39.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 18 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 18 9 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2350000, 1572⟩
  | 1 => ⟨284, 88, 43, 2350000, 1439⟩
  | _ => ⟨284, 88, 43, 2350000, 1572⟩
private def bonds : List AQInterval := [⟨0, 254, 3, 2471140, 3789903, 38045701264, 37118357873, 0⟩, ⟨1, 245, 2, 3789904, 6321414, 79618881307, 79046303524, 0⟩, ⟨0, 256, 2, 6321415, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_39)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_39)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_39)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_39.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_39.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (371460, 56330720, 19053520, 10181019140)
  | 1 => (371460, 56330720, 19053520, 10181019140)
  | _ => (371460, 56330720, 19053520, 10181019140)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_265_79_39.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_265_79_39.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 19 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 19 9 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2350000, 2064⟩
  | 1 => ⟨255, 80, 36, 2350000, 1523⟩
  | 2 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨284, 88, 43, 2350000, 2064⟩
private def bonds : List AQInterval := [⟨0, 250, 3, 2602211, 3964107, 33115210550, 32418788802, 0⟩, ⟨1, 233, 2, 3964108, 6584266, 53123605830, 52863010928, 0⟩, ⟨2, 259, 2, 6584267, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_80_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_80_36)
  | 2 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_80_36.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (359640, 52811580, 18566304, 9204077820)
  | 2 => (487784, 79655026, 27846962, 15450598174)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_255_80_36.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_39)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
  | 2 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_39)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_39)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_39.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_39.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (369820, 55896120, 18967420, 10065850140)
  | 1 => (264660, 35647480, 12134628, 5717559100)
  | 2 => (369820, 55896120, 18967420, 10065850140)
  | _ => (369820, 55896120, 18967420, 10065850140)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_264_79_39.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_235_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_264_79_39.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3200 6950000 (466, 148, 74, 2350000) 20 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 20 9 4 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2350000, 2057⟩
  | 1 => ⟨255, 80, 36, 2350000, 1623⟩
  | 2 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨284, 88, 43, 2350000, 2057⟩
private def bonds : List AQInterval := [⟨0, 252, 3, 2733282, 4103007, 16498366556, 15809157766, 0⟩, ⟨1, 235, 2, 4103008, 6764991, 56387749330, 56093731698, 0⟩, ⟨2, 261, 2, 6764992, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_80_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_80_36)
  | 2 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_80_36.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (359640, 52811580, 18566304, 9204077820)
  | 2 => (487784, 79655026, 27846962, 15450598174)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_255_80_36.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_39)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
  | 2 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_39)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_39)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_39.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_39.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (368180, 55463160, 18881320, 9951548700)
  | 1 => (263340, 35337280, 12072632, 5644662100)
  | 2 => (368180, 55463160, 18881320, 9951548700)
  | _ => (368180, 55463160, 18881320, 9951548700)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_263_79_39.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_234_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_263_79_39.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3200 6950000 (466, 148, 74, 2350000) 21 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 21 9 4 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2350000, 1572⟩
  | 1 => ⟨255, 80, 36, 2350000, 1547⟩
  | _ => ⟨284, 88, 43, 2350000, 1572⟩
private def bonds : List AQInterval := [⟨0, 262, 3, 2864353, 4143038, 0, 0, 0⟩, ⟨1, 235, 2, 4143039, 6738654, 43803505830, 43511299676, 0⟩, ⟨0, 261, 2, 6738655, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_80_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_80_36)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_80_36.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (359640, 52811580, 18566304, 9204077820)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_255_80_36.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_39)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_39)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_39.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_71_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (366540, 55031840, 18795220, 9838111540)
  | 1 => (262020, 35028400, 12010636, 5572384180)
  | _ => (366540, 55031840, 18795220, 9838111540)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_262_79_39.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_233_71_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 22 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 22 9 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 2350000, 1881⟩
  | 1 => ⟨269, 87, 43, 2350000, 1441⟩
  | 2 => ⟨300, 93, 43, 2350000, 1500⟩
  | _ => ⟨300, 93, 43, 2350000, 1881⟩
private def bonds : List AQInterval := [⟨0, 268, 3, 2995424, 4240162, 47269089094, 46439470520, 0⟩, ⟨1, 244, 2, 4240163, 6558415, 90707040655, 90390196039, 0⟩, ⟨2, 270, 2, 6558416, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_87_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_87_43)
  | 2 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_87_43.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_93_43.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (448470, 69746820, 25283280, 12838141470)
  | 2 => (571098, 98518706, 34375264, 20185283404)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_300_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_269_87_43.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_300_93_43.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_84_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_84_39)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_78_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_78_39)
  | 2 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_84_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_84_39)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_84_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_84_39)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_84_39.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_78_39.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_84_39.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (434240, 68976540, 23620520, 13038957140)
  | 1 => (332800, 47210800, 16825120, 7941330800)
  | 2 => (434240, 68976540, 23620520, 13038957140)
  | _ => (434240, 68976540, 23620520, 13038957140)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_277_84_39.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_246_78_39.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_277_84_39.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3200 6950000 (466, 148, 74, 2350000) 23 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 23 9 4 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 2350000, 1927⟩
  | 1 => ⟨274, 91, 43, 2350000, 1420⟩
  | 2 => ⟨300, 93, 43, 2350000, 1500⟩
  | _ => ⟨300, 93, 43, 2350000, 1927⟩
private def bonds : List AQInterval := [⟨0, 270, 3, 3126495, 4417163, 28471445748, 27671567292, 0⟩, ⟨1, 251, 2, 4417164, 6855090, 110703123968, 110247295738, 0⟩, ⟨2, 273, 2, 6855091, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_43)
  | 2 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_91_43.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_93_43.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (494802, 78655192, 29116274, 14764067010)
  | 2 => (571098, 98518706, 34375264, 20185283404)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_300_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_91_43.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_300_93_43.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_84_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_84_39)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_82_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_82_39)
  | 2 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_84_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_84_39)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_84_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_84_39)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_84_39.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_82_39.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_84_39.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (432400, 68466860, 23518020, 12897775780)
  | 1 => (369600, 53517640, 19603880, 9161781640)
  | 2 => (432400, 68466860, 23518020, 12897775780)
  | _ => (432400, 68466860, 23518020, 12897775780)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_276_84_39.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_250_82_39.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_276_84_39.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3200 6950000 (466, 148, 74, 2350000) 24 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 24 9 4 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 2350000, 1922⟩
  | 1 => ⟨284, 88, 43, 2350000, 1433⟩
  | _ => ⟨300, 93, 43, 2350000, 1922⟩
private def bonds : List AQInterval := [⟨0, 272, 3, 3257566, 4551991, 9671452414, 8894040256, 0⟩, ⟨1, 259, 2, 4551992, 6950000, 94901734374, 94420725333, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_300_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_84_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_84_39)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_39)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_84_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_84_39)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_84_39.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_39.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (430560, 67959020, 23415520, 12757611940)
  | 1 => (361620, 53747720, 18536920, 9502952940)
  | _ => (430560, 67959020, 23415520, 12757611940)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_275_84_39.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_259_79_39.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 25 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 25 9 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p25

namespace p26
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 2350000, 2027⟩
  | 1 => ⟨274, 91, 43, 2350000, 1437⟩
  | _ => ⟨300, 93, 43, 2350000, 2027⟩
private def bonds : List AQInterval := [⟨0, 274, 3, 3388637, 4563163, 3219889346, 2381418212, 0⟩, ⟨1, 252, 2, 4563164, 6950000, 95707778147, 95280992948, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_91_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (494802, 78655192, 29116274, 14764067010)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_300_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_91_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_84_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_84_39)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_82_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_82_39)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_84_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_84_39)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_84_39.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_82_39.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (428720, 67453020, 23313020, 12618461940)
  | 1 => (366080, 52639400, 19412240, 8942659880)
  | _ => (428720, 67453020, 23313020, 12618461940)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 26) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_84_39.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_248_82_39.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 26 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 26 9 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p26

namespace p27
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 2350000, 1939⟩
  | 1 => ⟨305, 100, 47, 2350000, 1500⟩
  | _ => ⟨305, 100, 47, 2350000, 1939⟩
private def bonds : List AQInterval := [⟨0, 281, 3, 3519708, 4872283, 40630155892, 39772840593, 0⟩, ⟨1, 264, 2, 4872284, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_100_47)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_100_47)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_100_47.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_305_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_305_100_47.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_43)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_43)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_91_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_91_43.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (503426, 81039728, 29637322, 15423401994)
  | 1 => (503426, 81039728, 29637322, 15423401994)
  | _ => (503426, 81039728, 29637322, 15423401994)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 27) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_278_91_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_278_91_43.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 27 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 27 9 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p27

namespace p28
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 2350000, 1929⟩
  | 1 => ⟨305, 100, 47, 2350000, 1500⟩
  | _ => ⟨305, 100, 47, 2350000, 1929⟩
private def bonds : List AQInterval := [⟨0, 284, 3, 3650779, 5035853, 20363755892, 19435685390, 0⟩, ⟨1, 265, 2, 5035854, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_100_47)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_100_47)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_100_47.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_305_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_305_100_47.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_43)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_43)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_91_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_91_43.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (501270, 80440360, 29507060, 15256777690)
  | 1 => (501270, 80440360, 29507060, 15256777690)
  | _ => (501270, 80440360, 29507060, 15256777690)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 28) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_277_91_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_277_91_43.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 28 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 28 9 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p28

namespace p29
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 2350000, 1500⟩
  | _ => ⟨305, 100, 47, 2350000, 1500⟩
private def bonds : List AQInterval := [⟨0, 294, 3, 3781850, 5108216, 0, 0, 0⟩, ⟨0, 265, 2, 5108217, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_43)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_91_43.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (499114, 79843148, 29376798, 15091349966)
  | _ => (499114, 79843148, 29376798, 15091349966)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 29) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_276_91_43.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 29 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 29 9 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p29

namespace p30
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 2350000, 1500⟩
  | 1 => ⟨289, 100, 48, 2350000, 1234⟩
  | _ => ⟨305, 100, 47, 2350000, 1500⟩
private def bonds : List AQInterval := [⟨0, 292, 3, 3912921, 4851966, 0, 0, 0⟩, ⟨1, 265, 2, 4851967, 6950000, 136165217623, 135729851143, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_100_47)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_100_48, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_100_48)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_100_47)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_100_48.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (623280, 105082411, 40291622, 20842890929)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_305_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_289_100_48.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_43)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_44, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_44)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_43)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_91_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_91_44.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (496958, 79248092, 29246536, 14927114510)
  | 1 => (463320, 70151040, 27239130, 12481155000)
  | _ => (496958, 79248092, 29246536, 14927114510)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 30) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_275_91_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_259_91_44.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 30 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 30 9 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p30

namespace p31
private def book : Nat → BankSpec
  | 0 => ⟨309, 101, 48, 2350000, 893⟩
  | 1 => ⟨217, 80, 36, 2350000, 2297⟩
  | 2 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨309, 101, 48, 2350000, 893⟩
private def bonds : List AQInterval := [⟨0, 290, 3, 4043992, 4287376, 0, 0, 0⟩, ⟨1, 209, 2, 4287377, 6746072, 0, 0, 0⟩, ⟨2, 261, 2, 6746073, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_101_48, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_101_48)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_80_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_80_36)
  | 2 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_101_48, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_101_48)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_101_48.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_80_36.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (686637, 122837022, 44896299, 25979821560)
  | 1 => (296370, 37848225, 15217212, 5657636145)
  | 2 => (487784, 79655026, 27846962, 15450598174)
  | _ => (686637, 122837022, 44896299, 25979821560)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_309_101_48.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_217_80_36.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_92_44, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_92_44)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
  | 2 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_39)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_92_44, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_92_44)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_92_44.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_39.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (513765, 82823475, 30586170, 15770534115)
  | 1 => (199980, 22000000, 9096824, 2825004820)
  | 2 => (351780, 51223760, 18020320, 8855528500)
  | _ => (513765, 82823475, 30586170, 15770534115)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 31) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_278_92_44.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_186_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_253_79_39.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3200 6950000 (466, 148, 74, 2350000) 31 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 31 9 4 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨217, 80, 36, 2350000, 2139⟩
  | 1 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨217, 80, 36, 2350000, 2139⟩
private def bonds : List AQInterval := [⟨0, 207, 2, 4175063, 6500141, 6650363, 0, 0⟩, ⟨1, 258, 2, 6500142, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_80_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_80_36)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_80_36, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_80_36)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_80_36.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (296370, 37848225, 15217212, 5657636145)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | _ => (296370, 37848225, 15217212, 5657636145)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_217_80_36.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_39)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_71_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_39.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (198660, 21754480, 9034828, 2779338100)
  | 1 => (350140, 50808840, 17934220, 8750553740)
  | _ => (198660, 21754480, 9034828, 2779338100)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 32) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_185_71_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_252_79_39.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 32 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 32 9 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p32

namespace p33
private def book : Nat → BankSpec
  | 0 => ⟨223, 83, 38, 2350000, 2245⟩
  | 1 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨223, 83, 38, 2350000, 2245⟩
private def bonds : List AQInterval := [⟨0, 213, 2, 4306134, 6942609, 3118010512, 2857035994, 0⟩, ⟨1, 263, 2, 6942610, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_83_38, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_83_38)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_83_38, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_83_38)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_83_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (327405, 43027595, 17461470, 6612745295)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | _ => (327405, 43027595, 17461470, 6612745295)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_223_83_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_74_34, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_74_34)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_39)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_74_34, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_74_34)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_74_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_39.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (220990, 24908730, 10486630, 3270904560)
  | 1 => (348500, 50395560, 17848120, 8646407180)
  | _ => (220990, 24908730, 10486630, 3270904560)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 33) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_190_74_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_251_79_39.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 33 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 33 9 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p33

namespace p34
private def book : Nat → BankSpec
  | 0 => ⟨223, 83, 38, 2350000, 2306⟩
  | _ => ⟨223, 83, 38, 2350000, 2306⟩
private def bonds : List AQInterval := [⟨0, 218, 2, 4437205, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_83_38, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_83_38)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_83_38, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_83_38)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_83_38.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (327405, 43027595, 17461470, 6612745295)
  | _ => (327405, 43027595, 17461470, 6612745295)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_223_83_38.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_74_34, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_74_34)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_74_34, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_74_34)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_74_34.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (219555, 24636080, 10416280, 3219101060)
  | _ => (219555, 24636080, 10416280, 3219101060)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 34) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_189_74_34.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 34 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 34 9 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p34

namespace p35
private def book : Nat → BankSpec
  | 0 => ⟨223, 83, 38, 2350000, 2306⟩
  | 1 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨223, 83, 38, 2350000, 2306⟩
private def bonds : List AQInterval := [⟨0, 218, 2, 4568276, 6628388, 0, 0, 0⟩, ⟨1, 260, 2, 6628389, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_83_38, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_83_38)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_83_38, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_83_38)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_83_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (327405, 43027595, 17461470, 6612745295)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | _ => (327405, 43027595, 17461470, 6612745295)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_223_83_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_74_34, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_74_34)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_39)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_74_34, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_74_34)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_74_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_39.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (218120, 24364865, 10345930, 3167841425)
  | 1 => (345220, 49573920, 17675920, 8440585540)
  | _ => (218120, 24364865, 10345930, 3167841425)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 35) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_188_74_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_249_79_39.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 35 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 35 9 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p35

namespace p36
private def book : Nat → BankSpec
  | 0 => ⟨223, 83, 38, 2350000, 306⟩
  | 1 => ⟨274, 91, 43, 2350000, 1441⟩
  | 2 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨223, 83, 38, 2350000, 306⟩
private def bonds : List AQInterval := [⟨0, 219, 2, 4699347, 4965336, 0, 0, 0⟩, ⟨1, 253, 2, 4965337, 6730994, 62224990759, 61784339257, 0⟩, ⟨2, 261, 2, 6730995, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_83_38, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_83_38)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_43)
  | 2 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_83_38, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_83_38)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_83_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_91_43.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (327405, 43027595, 17461470, 6612745295)
  | 1 => (494802, 78655192, 29116274, 14764067010)
  | 2 => (487784, 79655026, 27846962, 15450598174)
  | _ => (327405, 43027595, 17461470, 6612745295)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_223_83_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_91_43.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_74_34, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_74_34)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_82_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_82_39)
  | 2 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_39)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_74_34, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_74_34)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_74_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_82_39.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_39.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (216685, 24095085, 10275580, 3117122785)
  | 1 => (348480, 48353800, 18454040, 7898971080)
  | 2 => (343580, 49165560, 17589820, 8338903900)
  | _ => (216685, 24095085, 10275580, 3117122785)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 36) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_187_74_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_238_82_39.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_248_79_39.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3200 6950000 (466, 148, 74, 2350000) 36 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 36 9 4 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p36

namespace p37
private def book : Nat → BankSpec
  | 0 => ⟨223, 83, 38, 2350000, 306⟩
  | 1 => ⟨274, 91, 42, 2350000, 1096⟩
  | 2 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨223, 83, 38, 2350000, 306⟩
private def bonds : List AQInterval := [⟨0, 221, 2, 4830418, 4896234, 0, 0, 0⟩, ⟨1, 249, 2, 4896235, 5981945, 52968359514, 52511051509, 0⟩, ⟨2, 258, 2, 5981946, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_83_38, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_83_38)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_42)
  | 2 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_83_38, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_83_38)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_83_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_91_42.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (327405, 43027595, 17461470, 6612745295)
  | 1 => (493425, 78435225, 28994427, 14722882875)
  | 2 => (487784, 79655026, 27846962, 15450598174)
  | _ => (327405, 43027595, 17461470, 6612745295)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_223_83_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_91_42.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_74_34, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_74_34)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_82_38, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_82_38)
  | 2 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_39)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_74_34, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_74_34)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_74_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_82_38.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_39.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (215250, 23826740, 10205230, 3066942270)
  | 1 => (345735, 47798010, 18279430, 7777061370)
  | 2 => (341940, 48758840, 17503720, 8238037340)
  | _ => (215250, 23826740, 10205230, 3066942270)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 37) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_186_74_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_237_82_38.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_247_79_39.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2901 3200 6950000 (466, 148, 74, 2350000) 37 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 37 9 4 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p37

namespace p38
private def book : Nat → BankSpec
  | 0 => ⟨274, 91, 42, 2350000, 1146⟩
  | 1 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨274, 91, 42, 2350000, 1146⟩
private def bonds : List AQInterval := [⟨0, 251, 2, 4961489, 6115906, 57045601035, 56620731314, 0⟩, ⟨1, 259, 2, 6115907, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_42)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_42)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_91_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (493425, 78435225, 28994427, 14722882875)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | _ => (493425, 78435225, 28994427, 14722882875)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_91_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_82_38, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_82_38)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_39)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_82_38, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_82_38)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_82_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_39.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (343980, 47382075, 18184010, 7678484775)
  | 1 => (340300, 48353760, 17417620, 8137982580)
  | _ => (343980, 47382075, 18184010, 7678484775)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 38) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_236_82_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_246_79_39.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 38 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 38 9 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p38

namespace p39
private def book : Nat → BankSpec
  | 0 => ⟨274, 91, 42, 2350000, 1298⟩
  | 1 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨274, 91, 42, 2350000, 1298⟩
private def bonds : List AQInterval := [⟨0, 253, 2, 5092560, 6487341, 44672851035, 44346211260, 0⟩, ⟨1, 260, 2, 6487342, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_42)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_42)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_91_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (493425, 78435225, 28994427, 14722882875)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | _ => (493425, 78435225, 28994427, 14722882875)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_91_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_82_38, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_82_38)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_39)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_82_38, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_82_38)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_82_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_39.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (342225, 46967895, 18088590, 7580738295)
  | 1 => (338660, 47950320, 17331520, 8038736340)
  | _ => (342225, 46967895, 18088590, 7580738295)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 39) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_235_82_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_245_79_39.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 39 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 39 9 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p39

namespace p40
private def book : Nat → BankSpec
  | 0 => ⟨274, 91, 42, 2350000, 1352⟩
  | 1 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨274, 91, 42, 2350000, 1352⟩
private def bonds : List AQInterval := [⟨0, 255, 2, 5223631, 6732760, 32300101035, 31865314552, 0⟩, ⟨1, 261, 2, 6732761, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_42)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_42)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_91_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (493425, 78435225, 28994427, 14722882875)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | _ => (493425, 78435225, 28994427, 14722882875)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_91_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_82_38, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_82_38)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_39)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_82_38, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_82_38)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_82_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_39.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (340470, 46555470, 17993170, 7483818420)
  | 1 => (337020, 47548520, 17245420, 7940295340)
  | _ => (340470, 46555470, 17993170, 7483818420)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 40) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_234_82_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_244_79_39.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 40 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 40 9 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p40

namespace p41
private def book : Nat → BankSpec
  | 0 => ⟨274, 91, 42, 2350000, 1516⟩
  | 1 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨274, 91, 42, 2350000, 1516⟩
private def bonds : List AQInterval := [⟨0, 257, 2, 5354702, 6933786, 36130592595, 35801603175, 0⟩, ⟨1, 263, 2, 6933787, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_42)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_42, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_42)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_91_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (493425, 78435225, 28994427, 14722882875)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | _ => (493425, 78435225, 28994427, 14722882875)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_274_91_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_82_38, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_82_38)
  | 1 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_39)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_82_38, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_82_38)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_82_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_39.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (338715, 46144800, 17897750, 7387721640)
  | 1 => (335380, 47148360, 17159320, 7842656300)
  | _ => (338715, 46144800, 17897750, 7387721640)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 41) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_233_82_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_243_79_39.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2901 3200 6950000 (466, 148, 74, 2350000) 41 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 41 9 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p41

namespace p42
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2350000, 1505⟩
  | _ => ⟨284, 88, 43, 2350000, 1505⟩
private def bonds : List AQInterval := [⟨0, 264, 2, 5485773, 6950000, 25872854410, 25551777010, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_88_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_88_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_284_88_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_39)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_79_39)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_79_39.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (333740, 46749840, 17073220, 7745815940)
  | _ => (333740, 46749840, 17073220, 7745815940)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 42) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_242_79_39.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 42 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 42 9 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p42

namespace p43
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 2350000, 1153⟩
  | _ => ⟨305, 100, 47, 2350000, 1153⟩
private def bonds : List AQInterval := [⟨0, 281, 2, 5616844, 6950000, 96902257398, 96233139350, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_91_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_91_43)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_91_43.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (468930, 71708560, 27553130, 12898588010)
  | _ => (468930, 71708560, 27553130, 12898588010)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 43) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_262_91_43.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 43 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 43 9 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p43

namespace p44
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 2350000, 1184⟩
  | _ => ⟨300, 93, 43, 2350000, 1184⟩
private def bonds : List AQInterval := [⟨0, 278, 2, 5747915, 6950000, 41509650549, 41031319737, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_93_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_93_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_300_93_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_84_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_84_39)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_84_39, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_84_39)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_84_39.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (395600, 58659660, 21468020, 10282933380)
  | _ => (395600, 58659660, 21468020, 10282933380)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 44) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_256_84_39.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 44 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 44 9 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p44

namespace p45
private def book : Nat → BankSpec
  | 0 => ⟨191, 71, 32, 2350000, 669⟩
  | _ => ⟨191, 71, 32, 2350000, 669⟩
private def bonds : List AQInterval := [⟨0, 165, 1, 5878986, 6950000, 19285901537, 19172869041, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_71_32.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (206580, 23247400, 9406804, 3060776620)
  | _ => (206580, 23247400, 9406804, 3060776620)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_191_71_32.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_62_28, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_62_28)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_62_28, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_62_28)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_62_28.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (117740, 10332700, 4652760, 1048860400)
  | _ => (117740, 10332700, 4652760, 1048860400)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 45) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_146_62_28.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 45 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 45 9 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p45

namespace p46
private def book : Nat → BankSpec
  | 0 => ⟨191, 71, 32, 2350000, 838⟩
  | _ => ⟨191, 71, 32, 2350000, 838⟩
private def bonds : List AQInterval := [⟨0, 163, 1, 6010057, 6950000, 15461664433, 15392002370, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_71_32.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (206580, 23247400, 9406804, 3060776620)
  | _ => (206580, 23247400, 9406804, 3060776620)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_191_71_32.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_62_28, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_62_28)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_62_28, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_62_28)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_62_28.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (116725, 10184510, 4611145, 1027224660)
  | _ => (116725, 10184510, 4611145, 1027224660)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 46) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_145_62_28.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 46 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 46 9 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p46

namespace p47
private def book : Nat → BankSpec
  | 0 => ⟨191, 71, 32, 2350000, 883⟩
  | _ => ⟨191, 71, 32, 2350000, 883⟩
private def bonds : List AQInterval := [⟨0, 163, 1, 6141128, 6950000, 4587455165, 4542497895, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_71_32.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (206580, 23247400, 9406804, 3060776620)
  | _ => (206580, 23247400, 9406804, 3060776620)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_191_71_32.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_62_28, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_62_28)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_62_28, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_62_28)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_62_28.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (115710, 10037335, 4569530, 1005884285)
  | _ => (115710, 10037335, 4569530, 1005884285)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 47) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_144_62_28.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 47 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 47 9 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p47

namespace p48
private def book : Nat → BankSpec
  | 0 => ⟨191, 71, 32, 2350000, 2262⟩
  | _ => ⟨191, 71, 32, 2350000, 2262⟩
private def bonds : List AQInterval := [⟨0, 163, 1, 6272199, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_71_32.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (206580, 23247400, 9406804, 3060776620)
  | _ => (206580, 23247400, 9406804, 3060776620)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_191_71_32.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_62_28, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_62_28)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_62_28, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_62_28)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_62_28.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (114695, 9891175, 4527915, 984837245)
  | _ => (114695, 9891175, 4527915, 984837245)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 48) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_143_62_28.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 48 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 48 9 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p48

namespace p49
private def book : Nat → BankSpec
  | 0 => ⟨191, 71, 32, 2350000, 1035⟩
  | _ => ⟨191, 71, 32, 2350000, 1035⟩
private def bonds : List AQInterval := [⟨0, 162, 1, 6403270, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_71_32.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (206580, 23247400, 9406804, 3060776620)
  | _ => (206580, 23247400, 9406804, 3060776620)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_191_71_32.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_62_28, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_62_28)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_62_28, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_62_28)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_62_28.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (113680, 9746030, 4486300, 964081510)
  | _ => (113680, 9746030, 4486300, 964081510)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 49) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_142_62_28.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 49 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 49 9 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p49

namespace p50
private def book : Nat → BankSpec
  | 0 => ⟨191, 71, 32, 2350000, 2262⟩
  | _ => ⟨191, 71, 32, 2350000, 2262⟩
private def bonds : List AQInterval := [⟨0, 163, 1, 6534341, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_71_32)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_71_32.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (206580, 23247400, 9406804, 3060776620)
  | _ => (206580, 23247400, 9406804, 3060776620)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_191_71_32.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_62_28, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_62_28)
  | _ => (Koala7000.Anchor25QCert.UpperRegularCache7045.baseRank_62_28, Koala7000.Anchor25QCert.UpperRegularCache7045.tailRank_62_28)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.rank_eq_62_28.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (112665, 9601900, 4444685, 943615050)
  | _ => (112665, 9601900, 4444685, 943615050)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 50) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperRegularCache7045.groupStats_141_62_28.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2901 3200 6950000 (466, 148, 74, 2350000) 50 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : UpperRegularBook7045 50 9 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p50

theorem quote {m d : ℕ} (hl : 2901 ≤ m) (hh : m ≤ 3200)
    (hdl : 5 ≤ d) (hdh : d ≤ 50)
    (reg : ¬(4 = 1 ∧
      (9 = 2 ∧ d ≤ 11 ∨ 9 = 3 ∧ 5 ≤ d ∧ d ≤ 11))) :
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

end Koala7000.Anchor25QCert.UpperRegular7045R9H4

end BundlePiece6
