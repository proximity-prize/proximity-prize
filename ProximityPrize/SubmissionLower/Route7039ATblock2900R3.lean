import ProximityPrize.SubmissionLower.Rated7039
import ProximityPrize.SubmissionLower.RouteStats7039AG11
import ProximityPrize.SubmissionLower.RouteStats7039AG12
import ProximityPrize.SubmissionLower.RouteStats7039AG5
import ProximityPrize.SubmissionLower.RouteStats7039AG6

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 62000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

namespace block2900_7_3
def book : Nat → BankSpec
  | 0 => ⟨384, 117, 58, 4200000, 1601⟩
  | 1 => ⟨191, 55, 25, 3200000, 2246⟩
  | _ => ⟨384, 117, 58, 4200000, 1601⟩
theorem valid : ∀ i : Fin 2, (book i).D ≤ (book i).A := by decide +kernel
def bonds : List AQInterval := [⟨0, 357, 14, 917494, 1213016, 0, 0, 0⟩, ⟨1, 167, 5, 1213017, 2331232, 25218130936, 24372832925, 0⟩, ⟨1, 196, 3, 2331233, 6560000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_117_58,tailRank_117_58)
  | 1 => (baseRank_55_25,tailRank_55_25)
  | _ => (baseRank_117_58,tailRank_117_58)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_117_58.symm
  | 1, _ => rank_eq_55_25.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1155810, 254678810, 87872240, 66725149660)
  | 1 => (132587, 14430221, 4712500, 1878510751)
  | _ => (1155810, 254678810, 87872240, 66725149660)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => scalarA_384_117_58.symm
  | 1, _ => scalarA_191_55_25.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_114_57,tailRank_114_57)
  | 1 => (baseRank_52_24,tailRank_52_24)
  | _ => (baseRank_114_57,tailRank_114_57)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => rank_eq_114_57.symm
  | 1, _ => rank_eq_52_24.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1079844, 233383387, 80005751, 60014502603)
  | 1 => (115275, 12059650, 3878600, 1511497400)
  | _ => (1079844, 233383387, 80005751, 60014502603)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 7) (b.w - 3) (b.u - 1)
  | 0, _ => scalarA_377_114_57.symm
  | 1, _ => scalarA_184_52_24.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
theorem tested : Rated.checkProfileCanon 2 book 2601 2900 hMaxHi (384, 129, 62, 4200000) 7 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)

end block2900_7_3

namespace block2900_9_3
def book : Nat → BankSpec
  | 0 => ⟨375, 121, 60, 4200000, 1596⟩
  | 1 => ⟨191, 60, 27, 3200000, 2251⟩
  | _ => ⟨375, 121, 60, 4200000, 1596⟩
theorem valid : ∀ i : Fin 2, (book i).D ≤ (book i).A := by decide +kernel
def bonds : List AQInterval := [⟨0, 360, 13, 1179636, 1405309, 46438786736, 40020055132, 0⟩, ⟨1, 171, 5, 1405310, 2484410, 17040861723, 16782563482, 0⟩, ⟨1, 150, 2, 2484411, 6560000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_121_60,tailRank_121_60)
  | 1 => (baseRank_60_27,tailRank_60_27)
  | _ => (baseRank_121_60,tailRank_121_60)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_121_60.symm
  | 1, _ => rank_eq_60_27.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1193221, 258632070, 93670685, 66331325580)
  | 1 => (154224, 16964878, 5963048, 2215853066)
  | _ => (1193221, 258632070, 93670685, 66331325580)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => scalarA_375_121_60.symm
  | 1, _ => scalarA_191_60_27.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_118_59,tailRank_118_59)
  | 1 => (baseRank_57_26,tailRank_57_26)
  | _ => (baseRank_118_59,tailRank_118_59)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => rank_eq_118_59.symm
  | 1, _ => rank_eq_57_26.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1108800, 234540300, 84884480, 58708266300)
  | 1 => (133488, 13986576, 4907538, 1740713184)
  | _ => (1108800, 234540300, 84884480, 58708266300)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 3) (b.u - 1)
  | 0, _ => scalarA_366_118_59.symm
  | 1, _ => scalarA_182_57_26.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
theorem tested : Rated.checkProfileCanon 2 book 2601 2900 hMaxHi (384, 129, 62, 4200000) 9 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)

end block2900_9_3

end Koala7000.Anchor25QCert
