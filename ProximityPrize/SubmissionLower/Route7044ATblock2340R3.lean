import ProximityPrize.SubmissionLower.Rated7039
import ProximityPrize.SubmissionLower.RouteStats7044AG11
import ProximityPrize.SubmissionLower.RouteStats7044AG12
import ProximityPrize.SubmissionLower.RouteStats7044AG6
import ProximityPrize.SubmissionLower.RouteStats7044AG7

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 62000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

namespace block2340_10_3_1
def book : Nat → BankSpec
  | 0 => ⟨360, 118, 57, 2350000, 2078⟩
  | 1 => ⟨336, 122, 55, 2350000, 2458⟩
  | 2 => ⟨275, 118, 57, 2350000, 1993⟩
  | 3 => ⟨191, 71, 32, 2350000, 2262⟩
  | _ => ⟨360, 118, 57, 2350000, 2078⟩
theorem valid : ∀ i : Fin 4, (book i).D ≤ (book i).A := by decide +kernel
def bonds : List AQInterval := [⟨0, 357, 12, 1310707, 1428774, 12953487808, 2765532486, 0⟩, ⟨1, 335, 11, 1428775, 1523663, 0, 0, 0⟩, ⟨2, 281, 9, 1523664, 1675194, 54956155342, 52185477161, 0⟩, ⟨2, 292, 9, 1675195, 1913510, 0, 0, 0⟩, ⟨2, 281, 7, 1913511, 2259618, 95126996948, 92368882907, 0⟩, ⟨3, 149, 1, 2259619, 6000000, 139363226753, 139326560243, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_118_57,tailRank_118_57)
  | 1 => (baseRank_122_55,tailRank_122_55)
  | 2 => (baseRank_118_57,tailRank_118_57)
  | 3 => (baseRank_71_32,tailRank_71_32)
  | _ => (baseRank_118_57,tailRank_118_57)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_118_57.symm
  | 1, _ => rank_eq_122_55.symm
  | 2, _ => rank_eq_118_57.symm
  | 3, _ => rank_eq_71_32.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1085992, 226435625, 83047184, 55791946293)
  | 1 => (1051008, 207394152, 82476576, 47934847912)
  | 2 => (780332, 129235745, 59065199, 24698377133)
  | 3 => (206580, 23247400, 9406804, 3060776620)
  | _ => (1085992, 226435625, 83047184, 55791946293)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => scalarA_360_118_57.symm
  | 1, _ => scalarA_336_122_55.symm
  | 2, _ => scalarA_275_118_57.symm
  | 3, _ => scalarA_191_71_32.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_115_56,tailRank_115_56)
  | 1 => (baseRank_119_54,tailRank_119_54)
  | 2 => (baseRank_115_56,tailRank_115_56)
  | 3 => (baseRank_68_31,tailRank_68_31)
  | _ => (baseRank_115_56,tailRank_115_56)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => rank_eq_115_56.symm
  | 1, _ => rank_eq_119_54.symm
  | 2, _ => rank_eq_115_56.symm
  | 3, _ => rank_eq_68_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1003770, 203542440, 74814704, 48764841210)
  | 1 => (971025, 186048995, 74346415, 41734531685)
  | 2 => (713070, 114006840, 52582614, 21012875010)
  | 3 => (179968, 19221616, 7851040, 2399870544)
  | _ => (1003770, 203542440, 74814704, 48764841210)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 3) (b.u - 1)
  | 0, _ => scalarA_350_115_56.symm
  | 1, _ => scalarA_326_119_54.symm
  | 2, _ => scalarA_265_115_56.symm
  | 3, _ => scalarA_181_68_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
theorem tested : Rated.checkProfileCanon 4 book 151 2340 hMaxLo (383, 122, 58, 2350000) 10 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)

end block2340_10_3_1

namespace block2340_11_3_1
def book : Nat → BankSpec
  | 0 => ⟨336, 122, 55, 2350000, 2458⟩
  | 1 => ⟨275, 118, 57, 2350000, 1993⟩
  | 2 => ⟨191, 71, 32, 2350000, 2262⟩
  | _ => ⟨336, 122, 55, 2350000, 2458⟩
theorem valid : ∀ i : Fin 3, (book i).D ≤ (book i).A := by decide +kernel
def bonds : List AQInterval := [⟨0, 339, 11, 1441778, 1586319, 7770363213, 2690916129, 0⟩, ⟨1, 286, 9, 1586320, 1761595, 51352206814, 49750619471, 0⟩, ⟨1, 285, 8, 1761596, 2033363, 16109421725, 13400522471, 0⟩, ⟨1, 287, 7, 2033364, 2420465, 50529539047, 47036239774, 0⟩, ⟨2, 151, 1, 2420466, 6000000, 131758767478, 131692816408, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_55,tailRank_122_55)
  | 1 => (baseRank_118_57,tailRank_118_57)
  | 2 => (baseRank_71_32,tailRank_71_32)
  | _ => (baseRank_122_55,tailRank_122_55)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_122_55.symm
  | 1, _ => rank_eq_118_57.symm
  | 2, _ => rank_eq_71_32.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1051008, 207394152, 82476576, 47934847912)
  | 1 => (780332, 129235745, 59065199, 24698377133)
  | 2 => (206580, 23247400, 9406804, 3060776620)
  | _ => (1051008, 207394152, 82476576, 47934847912)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => scalarA_336_122_55.symm
  | 1, _ => scalarA_275_118_57.symm
  | 2, _ => scalarA_191_71_32.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_119_54,tailRank_119_54)
  | 1 => (baseRank_115_56,tailRank_115_56)
  | 2 => (baseRank_68_31,tailRank_68_31)
  | _ => (baseRank_119_54,tailRank_119_54)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => rank_eq_119_54.symm
  | 1, _ => rank_eq_115_56.symm
  | 2, _ => rank_eq_68_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (967395, 184865615, 74060140, 41348749805)
  | 1 => (709650, 113100540, 52321060, 20772705510)
  | 2 => (178752, 19001520, 7796304, 2360033168)
  | _ => (967395, 184865615, 74060140, 41348749805)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 3) (b.u - 1)
  | 0, _ => scalarA_325_119_54.symm
  | 1, _ => scalarA_264_115_56.symm
  | 2, _ => scalarA_180_68_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
theorem tested : Rated.checkProfileCanon 3 book 151 2340 hMaxLo (383, 122, 58, 2350000) 11 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)

end block2340_11_3_1

end Koala7000.Anchor25QCert
