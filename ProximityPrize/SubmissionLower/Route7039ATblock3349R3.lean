import ProximityPrize.SubmissionLower.AnchorRankGroup7
import ProximityPrize.SubmissionLower.AnchorRankGroup6
import ProximityPrize.SubmissionLower.AnchorRankGroup43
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
  | 0 => ⟨384, 104, 52, 4200000, 1400⟩
  | 1 => ⟨191, 55, 25, 3200000, 2246⟩
  | _ => ⟨384, 104, 52, 4200000, 1400⟩
theorem valid : ∀ i : Fin 2, (book i).D ≤ (book i).A := by decide +kernel
def bonds : List AQInterval := [⟨0, 333, 14, 655352, 720061, 109564657030, 105924540607, 0⟩, ⟨0, 335, 14, 720062, 886779, 0, 0, 0⟩, ⟨1, 162, 6, 886780, 1668183, 33881077713, 33669526338, 0⟩, ⟨1, 173, 2, 1668184, 6560000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_104_52,tailRank_104_52)
  | 1 => (baseRank_55_25,tailRank_55_25)
  | _ => (baseRank_104_52,tailRank_104_52)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_104_52.symm
  | 1, _ => rank_eq_55_25.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (935397, 203259240, 63386622, 53029796388)
  | 1 => (132587, 14430221, 4712500, 1878510751)
  | _ => (935397, 203259240, 63386622, 53029796388)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => scalarA_384_104_52.symm
  | 1, _ => scalarA_191_55_25.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_101_51,tailRank_101_51)
  | 1 => (baseRank_52_24,tailRank_52_24)
  | _ => (baseRank_101_51,tailRank_101_51)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => rank_eq_101_51.symm
  | 1, _ => rank_eq_52_24.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (873834, 187069870, 57520554, 48146454460)
  | 1 => (116725, 12328625, 3928500, 1561392625)
  | _ => (873834, 187069870, 57520554, 48146454460)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 5) (b.w - 3) (b.u - 1)
  | 0, _ => scalarA_379_101_51.symm
  | 1, _ => scalarA_186_52_24.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
theorem tested : Rated.checkProfileCanon 2 book 2601 3322 hMaxHi (384, 129, 62, 4200000) 5 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)

end block3349_5_3

end Koala7000.Anchor25QCert
