import ProximityPrize.SubmissionLower.Rated7039
import ProximityPrize.SubmissionLower.RouteStats7044AG6
import ProximityPrize.SubmissionLower.RouteStats7044AG7
import ProximityPrize.SubmissionLower.RouteStats7044AG8

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 62000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

namespace block2600_1_2_1
def book : Nat → BankSpec
  | 0 => ⟨269, 73, 36, 2350000, 2342⟩
  | 1 => ⟨259, 70, 34, 2350000, 2329⟩
  | 2 => ⟨259, 74, 36, 2350000, 2333⟩
  | 3 => ⟨274, 79, 36, 2350000, 2353⟩
  | 4 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨269, 73, 36, 2350000, 2342⟩
theorem valid : ∀ i : Fin 5, (book i).D ≤ (book i).A := by decide +kernel
def bonds : List AQInterval := [⟨0, 216, 17, 133669, 215879, 39190423662, 36576900402, 0⟩, ⟨0, 221, 17, 215880, 287115, 0, 0, 0⟩, ⟨1, 217, 16, 287116, 335099, 8823956695, 6769080412, 0⟩, ⟨0, 229, 17, 335100, 356291, 283446890, 152104002, 0⟩, ⟨0, 228, 16, 356292, 362497, 9733558119, 9767416229, 0⟩, ⟨0, 226, 15, 362498, 373596, 0, 0, 1⟩, ⟨0, 228, 15, 373597, 407133, 0, 0, 1⟩, ⟨2, 224, 15, 407134, 448264, 0, 0, 1⟩, ⟨3, 225, 10, 448265, 528227, 0, 0, 1⟩, ⟨4, 218, 1, 528228, 6000000, 0, 0, 1⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_73_36,tailRank_73_36)
  | 1 => (baseRank_70_34,tailRank_70_34)
  | 2 => (baseRank_74_36,tailRank_74_36)
  | 3 => (baseRank_79_36,tailRank_79_36)
  | 4 => (baseRank_88_43,tailRank_88_43)
  | _ => (baseRank_73_36,tailRank_73_36)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_73_36.symm
  | 1, _ => rank_eq_70_34.symm
  | 2, _ => rank_eq_74_36.symm
  | 3, _ => rank_eq_79_36.symm
  | 4, _ => rank_eq_88_43.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (328301, 49983300, 15593243, 9139861878)
  | 1 => (291375, 42692265, 13265280, 7515886035)
  | 2 => (321789, 47451131, 15469885, 8369284079)
  | 3 => (383394, 59872956, 19610370, 11174625374)
  | 4 => (487784, 79655026, 27846962, 15450598174)
  | _ => (328301, 49983300, 15593243, 9139861878)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => scalarA_269_73_36.symm
  | 1, _ => scalarA_259_70_34.symm
  | 2, _ => scalarA_259_74_36.symm
  | 3, _ => scalarA_274_79_36.symm
  | 4, _ => scalarA_284_88_43.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_71_35,tailRank_71_35)
  | 1 => (baseRank_68_33,tailRank_68_33)
  | 2 => (baseRank_72_35,tailRank_72_35)
  | 3 => (baseRank_77_35,tailRank_77_35)
  | 4 => (baseRank_86_42,tailRank_86_42)
  | _ => (baseRank_71_35,tailRank_71_35)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_71_35.symm
  | 1, _ => rank_eq_68_33.symm
  | 2, _ => rank_eq_72_35.symm
  | 3, _ => rank_eq_77_35.symm
  | 4, _ => rank_eq_86_42.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (311022, 47049792, 14374278, 8564997318)
  | 1 => (275400, 40083450, 12185175, 7023875550)
  | 2 => (305064, 44688342, 14276082, 7845232506)
  | 3 => (364554, 56576562, 18179742, 10512791016)
  | 4 => (466335, 75700425, 26029276, 14620580715)
  | _ => (311022, 47049792, 14374278, 8564997318)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 1) (b.w - 2) (b.u - 1)
  | 0, _ => scalarA_268_71_35.symm
  | 1, _ => scalarA_258_68_33.symm
  | 2, _ => scalarA_258_72_35.symm
  | 3, _ => scalarA_273_77_35.symm
  | 4, _ => scalarA_283_86_42.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
theorem tested : Rated.checkProfileCanon 5 book 151 2600 hMaxLo (383, 122, 58, 2350000) 1 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)

end block2600_1_2_1

namespace block2600_9_2_1
def book : Nat → BankSpec
  | 0 => ⟨223, 83, 38, 2350000, 2306⟩
  | 1 => ⟨191, 71, 32, 2350000, 2262⟩
  | 2 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨223, 83, 38, 2350000, 2306⟩
theorem valid : ∀ i : Fin 3, (book i).D ≤ (book i).A := by decide +kernel
def bonds : List AQInterval := [⟨0, 232, 10, 1182237, 1273273, 6627058969, 5103049243, 0⟩, ⟨0, 228, 9, 1273274, 1379590, 6067827384, 4912636035, 0⟩, ⟨1, 195, 7, 1379591, 1525879, 22951385835, 21873223794, 0⟩, ⟨0, 235, 8, 1525880, 1722990, 36626607790, 35393752365, 0⟩, ⟨1, 200, 6, 1722991, 2006556, 699303644, 128363154, 0⟩, ⟨2, 223, 2, 2006557, 6000000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_83_38,tailRank_83_38)
  | 1 => (baseRank_71_32,tailRank_71_32)
  | 2 => (baseRank_88_43,tailRank_88_43)
  | _ => (baseRank_83_38,tailRank_83_38)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_83_38.symm
  | 1, _ => rank_eq_71_32.symm
  | 2, _ => rank_eq_88_43.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (327405, 43027595, 17461470, 6612745295)
  | 1 => (206580, 23247400, 9406804, 3060776620)
  | 2 => (487784, 79655026, 27846962, 15450598174)
  | _ => (327405, 43027595, 17461470, 6612745295)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => scalarA_223_83_38.symm
  | 1, _ => scalarA_191_71_32.symm
  | 2, _ => scalarA_284_88_43.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_81_37,tailRank_81_37)
  | 1 => (baseRank_69_31,tailRank_69_31)
  | 2 => (baseRank_86_42,tailRank_86_42)
  | _ => (baseRank_81_37,tailRank_81_37)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_81_37.symm
  | 1, _ => rank_eq_69_31.symm
  | 2, _ => rank_eq_86_42.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (298395, 37723740, 15516502, 5569176450)
  | 1 => (185328, 19929520, 8191712, 2503252544)
  | 2 => (450855, 71373765, 25144508, 13411197975)
  | _ => (298395, 37723740, 15516502, 5569176450)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 2) (b.u - 1)
  | 0, _ => scalarA_214_81_37.symm
  | 1, _ => scalarA_182_69_31.symm
  | 2, _ => scalarA_275_86_42.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
theorem tested : Rated.checkProfileCanon 3 book 151 2600 hMaxLo (383, 122, 58, 2350000) 9 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)

end block2600_9_2_1

namespace block2600_10_2_1
def book : Nat → BankSpec
  | 0 => ⟨191, 71, 32, 2350000, 2262⟩
  | _ => ⟨191, 71, 32, 2350000, 2262⟩
theorem valid : ∀ i : Fin 1, (book i).D ≤ (book i).A := by decide +kernel
def bonds : List AQInterval := [⟨0, 199, 8, 1313308, 1374510, 0, 0, 0⟩, ⟨0, 195, 7, 1374511, 1506721, 29604992129, 28960122374, 0⟩, ⟨0, 202, 7, 1506722, 1705502, 10623226789, 9951631645, 0⟩, ⟨0, 199, 6, 1705503, 1970203, 1165576214, 605785156, 0⟩, ⟨0, 172, 3, 1970204, 2535971, 122017072599, 121724056028, 0⟩, ⟨0, 173, 2, 2535972, 6000000, 0, 0, 0⟩]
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
  | 0 => (184080, 19702384, 8134768, 2461913792)
  | _ => (184080, 19702384, 8134768, 2461913792)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 2) (b.u - 1)
  | 0, _ => scalarA_181_69_31.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
theorem tested : Rated.checkProfileCanon 1 book 151 2600 hMaxLo (383, 122, 58, 2350000) 10 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)

end block2600_10_2_1

namespace block2600_11_2_1
def book : Nat → BankSpec
  | 0 => ⟨191, 71, 32, 2350000, 2262⟩
  | _ => ⟨191, 71, 32, 2350000, 2262⟩
theorem valid : ∀ i : Fin 1, (book i).D ≤ (book i).A := by decide +kernel
def bonds : List AQInterval := [⟨0, 199, 7, 1444379, 1631194, 3293041337, 2623043302, 0⟩, ⟨0, 196, 6, 1631195, 1850475, 19818722850, 19248160782, 0⟩, ⟨0, 206, 6, 1850476, 2143579, 11893241671, 11313934013, 0⟩, ⟨0, 177, 3, 2143580, 2829037, 118622552123, 118319691284, 0⟩, ⟨0, 175, 2, 2829038, 6000000, 0, 0, 0⟩]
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
theorem tested : Rated.checkProfileCanon 1 book 151 2600 hMaxLo (383, 122, 58, 2350000) 11 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)

end block2600_11_2_1

end Koala7000.Anchor25QCert
