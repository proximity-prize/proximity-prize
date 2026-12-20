import ProximityPrize.SubmissionLower.Rated7039
import ProximityPrize.SubmissionLower.RouteStats7044AG14
import ProximityPrize.SubmissionLower.RouteStats7044AG6
import ProximityPrize.SubmissionLower.RouteStats7044AG7
import ProximityPrize.SubmissionLower.RouteStats7044AG8

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 62000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

namespace block2750_10_3_1
def book : Nat → BankSpec
  | 0 => ⟨451, 148, 74, 2350000, 1699⟩
  | 1 => ⟨191, 71, 32, 2350000, 2262⟩
  | 2 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨451, 148, 74, 2350000, 1699⟩
theorem valid : ∀ i : Fin 3, (book i).D ≤ (book i).A := by decide +kernel
def bonds : List AQInterval := [⟨0, 446, 15, 1310707, 1616550, 33764682448, 17673420509, 0⟩, ⟨1, 165, 4, 1616551, 2999299, 56907855899, 56438416501, 0⟩, ⟨2, 261, 3, 2999300, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_148_74,tailRank_148_74)
  | 1 => (baseRank_71_32,tailRank_71_32)
  | 2 => (baseRank_88_43,tailRank_88_43)
  | _ => (baseRank_148_74,tailRank_148_74)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_148_74.symm
  | 1, _ => rank_eq_71_32.symm
  | 2, _ => rank_eq_88_43.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (2126250, 555504375, 204167850, 171441466875)
  | 1 => (206580, 23247400, 9406804, 3060776620)
  | 2 => (487784, 79655026, 27846962, 15450598174)
  | _ => (2126250, 555504375, 204167850, 171441466875)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => scalarA_451_148_74.symm
  | 1, _ => scalarA_191_71_32.symm
  | 2, _ => scalarA_284_88_43.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_145_73,tailRank_145_73)
  | 1 => (baseRank_68_31,tailRank_68_31)
  | 2 => (baseRank_85_42,tailRank_85_42)
  | _ => (baseRank_145_73,tailRank_145_73)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => rank_eq_145_73.symm
  | 1, _ => rank_eq_68_31.symm
  | 2, _ => rank_eq_85_42.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1996039, 510051438, 187754613, 153939675786)
  | 1 => (179968, 19221616, 7851040, 2399870544)
  | 2 => (439890, 69314366, 24257332, 12972672064)
  | _ => (1996039, 510051438, 187754613, 153939675786)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 3) (b.u - 1)
  | 0, _ => scalarA_441_145_73.symm
  | 1, _ => scalarA_181_68_31.symm
  | 2, _ => scalarA_274_85_42.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
theorem tested : Rated.checkProfileCanon 3 book 2601 2750 hMaxHi (466, 148, 74, 2350000) 10 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)

end block2750_10_3_1

namespace block2750_11_3_1
def book : Nat → BankSpec
  | 0 => ⟨451, 148, 74, 2350000, 1699⟩
  | 1 => ⟨191, 71, 32, 2350000, 2262⟩
  | 2 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨451, 148, 74, 2350000, 1699⟩
theorem valid : ∀ i : Fin 3, (book i).D ≤ (book i).A := by decide +kernel
def bonds : List AQInterval := [⟨0, 442, 14, 1441778, 1713463, 2281358152, 0, 0⟩, ⟨1, 168, 4, 1713464, 3134532, 45274195258, 44620810902, 0⟩, ⟨2, 263, 3, 3134533, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_148_74,tailRank_148_74)
  | 1 => (baseRank_71_32,tailRank_71_32)
  | 2 => (baseRank_88_43,tailRank_88_43)
  | _ => (baseRank_148_74,tailRank_148_74)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_148_74.symm
  | 1, _ => rank_eq_71_32.symm
  | 2, _ => rank_eq_88_43.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (2126250, 555504375, 204167850, 171441466875)
  | 1 => (206580, 23247400, 9406804, 3060776620)
  | 2 => (487784, 79655026, 27846962, 15450598174)
  | _ => (2126250, 555504375, 204167850, 171441466875)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => scalarA_451_148_74.symm
  | 1, _ => scalarA_191_71_32.symm
  | 2, _ => scalarA_284_88_43.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_145_73,tailRank_145_73)
  | 1 => (baseRank_68_31,tailRank_68_31)
  | 2 => (baseRank_85_42,tailRank_85_42)
  | _ => (baseRank_145_73,tailRank_145_73)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => rank_eq_145_73.symm
  | 1, _ => rank_eq_68_31.symm
  | 2, _ => rank_eq_85_42.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1990637, 507669156, 187233320, 152889089424)
  | 1 => (178752, 19001520, 7796304, 2360033168)
  | 2 => (437998, 68795958, 24150434, 12830628272)
  | _ => (1990637, 507669156, 187233320, 152889089424)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 3) (b.u - 1)
  | 0, _ => scalarA_440_145_73.symm
  | 1, _ => scalarA_180_68_31.symm
  | 2, _ => scalarA_273_85_42.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
theorem tested : Rated.checkProfileCanon 3 book 2601 2750 hMaxHi (466, 148, 74, 2350000) 11 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)

end block2750_11_3_1

end Koala7000.Anchor25QCert
