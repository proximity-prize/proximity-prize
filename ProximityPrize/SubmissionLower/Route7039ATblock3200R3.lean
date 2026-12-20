import ProximityPrize.SubmissionLower.Rated7039
import ProximityPrize.SubmissionLower.RouteStats7039AG12
import ProximityPrize.SubmissionLower.RouteStats7039AG5
import ProximityPrize.SubmissionLower.RouteStats7039AG6
import ProximityPrize.SubmissionLower.RouteStats7039AG7
import ProximityPrize.SubmissionLower.RouteStats7039AG9

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 62000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

namespace block3200_6_3
def book : Nat → BankSpec
  | 0 => ⟨360, 99, 47, 4100000, 2059⟩
  | 1 => ⟨191, 55, 25, 3200000, 2246⟩
  | _ => ⟨360, 99, 47, 4100000, 2059⟩
theorem valid : ∀ i : Fin 2, (book i).D ≤ (book i).A := by decide +kernel
def bonds : List AQInterval := [⟨0, 321, 13, 786423, 1107127, 0, 0, 0⟩, ⟨1, 163, 5, 1107128, 2205428, 33597528957, 33283974336, 0⟩, ⟨1, 194, 3, 2205429, 6560000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_99_47,tailRank_99_47)
  | 1 => (baseRank_55_25,tailRank_55_25)
  | _ => (baseRank_99_47,tailRank_99_47)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_99_47.symm
  | 1, _ => rank_eq_55_25.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (792456, 161713600, 51026680, 39576442808)
  | 1 => (132587, 14430221, 4712500, 1878510751)
  | _ => (792456, 161713600, 51026680, 39576442808)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => scalarA_360_99_47.symm
  | 1, _ => scalarA_191_55_25.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_96_46,tailRank_96_46)
  | 1 => (baseRank_52_24,tailRank_52_24)
  | _ => (baseRank_96_46,tailRank_96_46)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => rank_eq_96_46.symm
  | 1, _ => rank_eq_52_24.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (735879, 147431480, 45977139, 35464222240)
  | 1 => (116000, 12193775, 3903550, 1536310525)
  | _ => (735879, 147431480, 45977139, 35464222240)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 6) (b.w - 3) (b.u - 1)
  | 0, _ => scalarA_354_96_46.symm
  | 1, _ => scalarA_185_52_24.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
theorem tested : Rated.checkProfileCanon 2 book 2601 3200 hMaxHi (384, 129, 62, 4200000) 6 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)

end block3200_6_3

namespace block3200_10_3
def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 1613⟩
  | 1 => ⟨191, 71, 32, 3200000, 2262⟩
  | _ => ⟨384, 129, 62, 4200000, 1613⟩
theorem valid : ∀ i : Fin 2, (book i).D ≤ (book i).A := by decide +kernel
def bonds : List AQInterval := [⟨0, 380, 13, 1310707, 1629111, 14344740790, 7075949012, 0⟩, ⟨1, 166, 4, 1629112, 3050893, 76202098981, 75798768735, 0⟩, ⟨1, 198, 3, 3050894, 6560000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_129_62,tailRank_129_62)
  | 1 => (baseRank_71_32,tailRank_71_32)
  | _ => (baseRank_129_62,tailRank_129_62)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_129_62.symm
  | 1, _ => rank_eq_71_32.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1373022, 306366690, 114703302, 80603311488)
  | 1 => (206580, 23247400, 9406804, 3060776620)
  | _ => (1373022, 306366690, 114703302, 80603311488)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => scalarA_384_129_62.symm
  | 1, _ => scalarA_191_71_32.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_126_61,tailRank_126_61)
  | 1 => (baseRank_68_31,tailRank_68_31)
  | _ => (baseRank_126_61,tailRank_126_61)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => rank_eq_126_61.symm
  | 1, _ => rank_eq_68_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1276704, 277562065, 104186474, 71134518125)
  | 1 => (179968, 19221616, 7851040, 2399870544)
  | _ => (1276704, 277562065, 104186474, 71134518125)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 3) (b.u - 1)
  | 0, _ => scalarA_374_126_61.symm
  | 1, _ => scalarA_181_68_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
theorem tested : Rated.checkProfileCanon 2 book 2601 3200 hMaxHi (384, 129, 62, 4200000) 10 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)

end block3200_10_3

namespace block3200_11_3
def book : Nat → BankSpec
  | 0 => ⟨375, 129, 62, 4200000, 1604⟩
  | 1 => ⟨191, 71, 32, 3200000, 2262⟩
  | _ => ⟨375, 129, 62, 4200000, 1604⟩
theorem valid : ∀ i : Fin 2, (book i).D ≤ (book i).A := by decide +kernel
def bonds : List AQInterval := [⟨0, 374, 12, 1441778, 1805587, 0, 0, 0⟩, ⟨1, 153, 3, 1805588, 3460983, 108267675312, 108030813558, 0⟩, ⟨1, 199, 3, 3460984, 6560000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_129_62,tailRank_129_62)
  | 1 => (baseRank_71_32,tailRank_71_32)
  | _ => (baseRank_129_62,tailRank_129_62)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_129_62.symm
  | 1, _ => rank_eq_71_32.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1334466, 291715410, 111396180, 75035568048)
  | 1 => (206580, 23247400, 9406804, 3060776620)
  | _ => (1334466, 291715410, 111396180, 75035568048)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => scalarA_375_129_62.symm
  | 1, _ => scalarA_191_71_32.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_126_61,tailRank_126_61)
  | 1 => (baseRank_68_31,tailRank_68_31)
  | _ => (baseRank_126_61,tailRank_126_61)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => rank_eq_126_61.symm
  | 1, _ => rank_eq_68_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1235784, 262442125, 100757564, 65547362705)
  | 1 => (178752, 19001520, 7796304, 2360033168)
  | _ => (1235784, 262442125, 100757564, 65547362705)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 3) (b.u - 1)
  | 0, _ => scalarA_364_126_61.symm
  | 1, _ => scalarA_180_68_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
theorem tested : Rated.checkProfileCanon 2 book 2601 3200 hMaxHi (384, 129, 62, 4200000) 11 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)

end block3200_11_3

end Koala7000.Anchor25QCert
