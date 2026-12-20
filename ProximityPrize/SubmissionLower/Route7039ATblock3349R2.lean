import ProximityPrize.SubmissionLower.RouteStats7039AG10
import ProximityPrize.SubmissionLower.AnchorRankGroup5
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
  | 0 => ⟨275, 112, 54, 4100000, 1987⟩
  | _ => ⟨275, 112, 54, 4100000, 1987⟩
theorem valid : ∀ i : Fin 1, (book i).D ≤ (book i).A := by decide +kernel
def bonds : List AQInterval := [⟨0, 284, 12, 1182959, 1649389, 147549099249, 145231913469, 0⟩, ⟨0, 182, 1, 1649390, 6560000, 1231049220407, 1230779320354, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_112_54,tailRank_112_54)
  | _ => (baseRank_112_54,tailRank_112_54)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_112_54.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (713900, 117271055, 51396510, 22335623805)
  | _ => (713900, 117271055, 51396510, 22335623805)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_275_112_54.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_110_53,tailRank_110_53)
  | _ => (baseRank_110_53,tailRank_110_53)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_110_53.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663984, 105750153, 46914318, 19501878501)
  | _ => (663984, 105750153, 46914318, 19501878501)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 2) (b.u - 1)
  | 0, _ => scalarA_266_110_53.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
theorem tested : Rated.checkProfileCanon 1 book 2601 3322 hMaxHi (384, 129, 62, 4200000) 9 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)

end block3349_9_2
namespace block3349_10_2
def book : Nat → BankSpec
  | 0 => ⟨223, 83, 38, 3200000, 2306⟩
  | _ => ⟨223, 83, 38, 3200000, 2306⟩
theorem valid : ∀ i : Fin 1, (book i).D ≤ (book i).A := by decide +kernel
def bonds : List AQInterval := [⟨0, 232, 9, 1314030, 2026877, 16058814978, 15268768701, 0⟩, ⟨0, 163, 2, 2026878, 6560000, 0, 0, 0⟩]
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
theorem tested : Rated.checkProfileCanon 1 book 2601 3322 hMaxHi (384, 129, 62, 4200000) 10 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)

end block3349_10_2

namespace block3349_11_2
def book : Nat → BankSpec
  | 0 => ⟨191, 71, 32, 3200000, 2262⟩
  | _ => ⟨191, 71, 32, 3200000, 2262⟩
theorem valid : ∀ i : Fin 1, (book i).D ≤ (book i).A := by decide +kernel
def bonds : List AQInterval := [⟨0, 198, 7, 1445101, 2363157, 4351046841, 3972102798, 0⟩, ⟨0, 149, 2, 2363158, 6560000, 0, 0, 0⟩]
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
theorem tested : Rated.checkProfileCanon 1 book 2601 3322 hMaxHi (384, 129, 62, 4200000) 11 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)

end block3349_11_2

end Koala7000.Anchor25QCert
