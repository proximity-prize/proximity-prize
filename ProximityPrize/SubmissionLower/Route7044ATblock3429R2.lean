import ProximityPrize.SubmissionLower.Rated7039
import ProximityPrize.SubmissionLower.RouteStats7044AG10
import ProximityPrize.SubmissionLower.RouteStats7044AG5
import ProximityPrize.SubmissionLower.RouteStats7044AG6
import ProximityPrize.SubmissionLower.RouteStats7044AG7
import ProximityPrize.SubmissionLower.RouteStats7044AG8
import ProximityPrize.SubmissionLower.RouteStats7044AG9

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 62000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

namespace block3429_1_2_1
def book : Nat → BankSpec
  | 0 => ⟨377, 92, 44, 2350000, 2069⟩
  | 1 => ⟨191, 55, 25, 2350000, 2246⟩
  | 2 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨377, 92, 44, 2350000, 2069⟩
theorem valid : ∀ i : Fin 3, (book i).D ≤ (book i).A := by decide +kernel
def bonds : List AQInterval := [⟨0, 298, 22, 134498, 369019, 50144304155, 42973710349, 0⟩, ⟨1, 146, 8, 369020, 1014187, 0, 0, 1⟩, ⟨2, 240, 3, 1014188, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_92_44,tailRank_92_44)
  | 1 => (baseRank_55_25,tailRank_55_25)
  | 2 => (baseRank_88_43,tailRank_88_43)
  | _ => (baseRank_92_44,tailRank_92_44)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_92_44.symm
  | 1, _ => rank_eq_55_25.symm
  | 2, _ => rank_eq_88_43.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (732060, 154424235, 43927410, 39433857645)
  | 1 => (132587, 14430221, 4712500, 1878510751)
  | 2 => (487784, 79655026, 27846962, 15450598174)
  | _ => (732060, 154424235, 43927410, 39433857645)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => scalarA_377_92_44.symm
  | 1, _ => scalarA_191_55_25.symm
  | 2, _ => scalarA_284_88_43.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_90_43,tailRank_90_43)
  | 1 => (baseRank_53_24,tailRank_53_24)
  | 2 => (baseRank_86_42,tailRank_86_42)
  | _ => (baseRank_90_43,tailRank_90_43)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_90_43.symm
  | 1, _ => rank_eq_53_24.symm
  | 2, _ => rank_eq_86_42.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (701184, 147226288, 41171768, 37476996656)
  | 1 => (123375, 13307750, 4227050, 1721444000)
  | 2 => (466335, 75700425, 26029276, 14620580715)
  | _ => (701184, 147226288, 41171768, 37476996656)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 1) (b.w - 2) (b.u - 1)
  | 0, _ => scalarA_376_90_43.symm
  | 1, _ => scalarA_190_53_24.symm
  | 2, _ => scalarA_283_86_42.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
theorem tested : Rated.checkProfileCanon 3 book 2601 3429 hMaxHi (466, 148, 74, 2350000) 1 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)

end block3429_1_2_1

namespace block3429_9_2_1
def book : Nat → BankSpec
  | 0 => ⟨259, 101, 48, 2350000, 2360⟩
  | 1 => ⟨191, 71, 32, 2350000, 2262⟩
  | _ => ⟨259, 101, 48, 2350000, 2360⟩
theorem valid : ∀ i : Fin 2, (book i).D ≤ (book i).A := by decide +kernel
def bonds : List AQInterval := [⟨0, 271, 12, 1183066, 1680674, 5166562335, 2166217056, 0⟩, ⟨1, 127, 1, 1680675, 6950000, 104295036624, 104380930908, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_101_48,tailRank_101_48)
  | 1 => (baseRank_71_32,tailRank_71_32)
  | _ => (baseRank_101_48,tailRank_101_48)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_101_48.symm
  | 1, _ => rank_eq_71_32.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (554337, 85197672, 36019949, 15243875010)
  | 1 => (206580, 23247400, 9406804, 3060776620)
  | _ => (554337, 85197672, 36019949, 15243875010)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => scalarA_259_101_48.symm
  | 1, _ => scalarA_191_71_32.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_99_47,tailRank_99_47)
  | 1 => (baseRank_69_31,tailRank_69_31)
  | _ => (baseRank_99_47,tailRank_99_47)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_99_47.symm
  | 1, _ => rank_eq_69_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (512616, 76222480, 32625000, 13176756968)
  | 1 => (185328, 19929520, 8191712, 2503252544)
  | _ => (512616, 76222480, 32625000, 13176756968)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 2) (b.u - 1)
  | 0, _ => scalarA_250_99_47.symm
  | 1, _ => scalarA_182_69_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
theorem tested : Rated.checkProfileCanon 2 book 2601 3429 hMaxHi (466, 148, 74, 2350000) 9 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)

end block3429_9_2_1

namespace block3429_10_2_1
def book : Nat → BankSpec
  | 0 => ⟨223, 83, 38, 2350000, 2306⟩
  | 1 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨223, 83, 38, 2350000, 2306⟩
theorem valid : ∀ i : Fin 2, (book i).D ≤ (book i).A := by decide +kernel
def bonds : List AQInterval := [⟨0, 229, 9, 1314137, 1980107, 4438217671, 3106014662, 0⟩, ⟨1, 197, 1, 1980108, 6950000, 401831445853, 401902463787, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_83_38,tailRank_83_38)
  | 1 => (baseRank_88_43,tailRank_88_43)
  | _ => (baseRank_83_38,tailRank_83_38)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_83_38.symm
  | 1, _ => rank_eq_88_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (327405, 43027595, 17461470, 6612745295)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | _ => (327405, 43027595, 17461470, 6612745295)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => scalarA_223_83_38.symm
  | 1, _ => scalarA_284_88_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_81_37,tailRank_81_37)
  | 1 => (baseRank_86_42,tailRank_86_42)
  | _ => (baseRank_81_37,tailRank_81_37)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_81_37.symm
  | 1, _ => rank_eq_86_42.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (296685, 37357800, 15424751, 5490865290)
  | 1 => (448920, 70841640, 25033912, 13264863600)
  | _ => (296685, 37357800, 15424751, 5490865290)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 2) (b.u - 1)
  | 0, _ => scalarA_213_81_37.symm
  | 1, _ => scalarA_274_86_42.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
theorem tested : Rated.checkProfileCanon 2 book 2601 3429 hMaxHi (466, 148, 74, 2350000) 10 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)

end block3429_10_2_1

namespace block3429_11_2_1
def book : Nat → BankSpec
  | 0 => ⟨191, 71, 32, 2350000, 2262⟩
  | _ => ⟨191, 71, 32, 2350000, 2262⟩
theorem valid : ∀ i : Fin 1, (book i).D ≤ (book i).A := by decide +kernel
def bonds : List AQInterval := [⟨0, 196, 7, 1445208, 2319877, 0, 0, 0⟩, ⟨0, 153, 2, 2319878, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_71_32,tailRank_71_32)
  | _ => (baseRank_71_32,tailRank_71_32)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_71_32.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (206580, 23247400, 9406804, 3060776620)
  | _ => (206580, 23247400, 9406804, 3060776620)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => scalarA_191_71_32.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_69_31,tailRank_69_31)
  | _ => (baseRank_69_31,tailRank_69_31)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_69_31.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (182832, 19476496, 8077824, 2421028064)
  | _ => (182832, 19476496, 8077824, 2421028064)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 2) (b.u - 1)
  | 0, _ => scalarA_180_69_31.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
theorem tested : Rated.checkProfileCanon 1 book 2601 3429 hMaxHi (466, 148, 74, 2350000) 11 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)

end block3429_11_2_1

end Koala7000.Anchor25QCert
