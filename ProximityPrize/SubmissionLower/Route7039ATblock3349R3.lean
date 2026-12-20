import ProximityPrize.SubmissionLower.Rated7039
import ProximityPrize.SubmissionLower.RouteStats7039AG10
import ProximityPrize.SubmissionLower.RouteStats7039AG5

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 62000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

namespace block3349_5_3
def book : Nat → BankSpec
  | 0 => ⟨377, 104, 50, 4100000, 2081⟩
  | 1 => ⟨191, 55, 25, 3200000, 2246⟩
  | _ => ⟨377, 104, 50, 4100000, 2081⟩
theorem valid : ∀ i : Fin 2, (book i).D ≤ (book i).A := by decide +kernel
def bonds : List AQInterval := [⟨0, 330, 14, 655352, 985702, 70161166328, 65021664894, 0⟩, ⟨1, 169, 6, 985703, 1997791, 0, 0, 0⟩, ⟨1, 192, 3, 1997792, 6560000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_104_50,tailRank_104_50)
  | 1 => (baseRank_55_25,tailRank_55_25)
  | _ => (baseRank_104_50,tailRank_104_50)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_104_50.symm
  | 1, _ => rank_eq_55_25.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (914430, 195487930, 61891900, 50103871180)
  | 1 => (132587, 14430221, 4712500, 1878510751)
  | _ => (914430, 195487930, 61891900, 50103871180)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => scalarA_377_104_50.symm
  | 1, _ => scalarA_191_55_25.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_101_49,tailRank_101_49)
  | 1 => (baseRank_52_24,tailRank_52_24)
  | _ => (baseRank_101_49,tailRank_101_49)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => rank_eq_101_49.symm
  | 1, _ => rank_eq_52_24.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (854625, 179953550, 56208850, 45487501750)
  | 1 => (116725, 12328625, 3928500, 1561392625)
  | _ => (854625, 179953550, 56208850, 45487501750)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 5) (b.w - 3) (b.u - 1)
  | 0, _ => scalarA_372_101_49.symm
  | 1, _ => scalarA_186_52_24.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
theorem tested : Rated.checkProfileCanon 2 book 2601 3349 hMaxHi (384, 129, 62, 4200000) 5 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)

end block3349_5_3

end Koala7000.Anchor25QCert
