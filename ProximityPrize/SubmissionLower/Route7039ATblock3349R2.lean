import ProximityPrize.SubmissionLower.Rated7039
import ProximityPrize.SubmissionLower.RouteStats7039AG6
import ProximityPrize.SubmissionLower.RouteStats7039AG7
import ProximityPrize.SubmissionLower.RouteStats7039AG8

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 62000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

namespace block3349_9_2
def book : Nat → BankSpec
  | 0 => ⟨223, 83, 38, 3200000, 2306⟩
  | _ => ⟨223, 83, 38, 3200000, 2306⟩
theorem valid : ∀ i : Fin 1, (book i).D ≤ (book i).A := by decide +kernel
def bonds : List AQInterval := [⟨0, 228, 10, 1182986, 1718316, 3236921945, 2049331752, 0⟩, ⟨0, 135, 1, 1718317, 6560000, 300760453083, 301248242374, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_83_38,tailRank_83_38)
  | _ => (baseRank_83_38,tailRank_83_38)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_83_38.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (327405, 43027595, 17461470, 6612745295)
  | _ => (327405, 43027595, 17461470, 6612745295)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => scalarA_223_83_38.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_81_37,tailRank_81_37)
  | _ => (baseRank_81_37,tailRank_81_37)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_81_37.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (298395, 37723740, 15516502, 5569176450)
  | _ => (298395, 37723740, 15516502, 5569176450)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 2) (b.u - 1)
  | 0, _ => scalarA_214_81_37.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
theorem tested : Rated.checkProfileCanon 1 book 2601 3349 hMaxHi (384, 129, 62, 4200000) 9 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)

end block3349_9_2

namespace block3349_10_2
def book : Nat → BankSpec
  | 0 => ⟨223, 83, 38, 3200000, 2306⟩
  | _ => ⟨223, 83, 38, 3200000, 2306⟩
theorem valid : ∀ i : Fin 1, (book i).D ≤ (book i).A := by decide +kernel
def bonds : List AQInterval := [⟨0, 232, 9, 1314057, 2031776, 12781976786, 11655722502, 0⟩, ⟨0, 163, 2, 2031777, 6560000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_83_38,tailRank_83_38)
  | _ => (baseRank_83_38,tailRank_83_38)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_83_38.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (327405, 43027595, 17461470, 6612745295)
  | _ => (327405, 43027595, 17461470, 6612745295)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => scalarA_223_83_38.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_81_37,tailRank_81_37)
  | _ => (baseRank_81_37,tailRank_81_37)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_81_37.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (296685, 37357800, 15424751, 5490865290)
  | _ => (296685, 37357800, 15424751, 5490865290)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 2) (b.u - 1)
  | 0, _ => scalarA_213_81_37.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
theorem tested : Rated.checkProfileCanon 1 book 2601 3349 hMaxHi (384, 129, 62, 4200000) 10 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)

end block3349_10_2

namespace block3349_11_2
def book : Nat → BankSpec
  | 0 => ⟨191, 71, 32, 3200000, 2262⟩
  | _ => ⟨191, 71, 32, 3200000, 2262⟩
theorem valid : ∀ i : Fin 1, (book i).D ≤ (book i).A := by decide +kernel
def bonds : List AQInterval := [⟨0, 198, 7, 1445128, 2367560, 2650153931, 2108657993, 0⟩, ⟨0, 149, 2, 2367561, 6560000, 0, 0, 0⟩]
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
theorem tested : Rated.checkProfileCanon 1 book 2601 3349 hMaxHi (384, 129, 62, 4200000) 11 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)

end block3349_11_2

end Koala7000.Anchor25QCert
