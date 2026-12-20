import ProximityPrize.SubmissionLower.Rated7039
import ProximityPrize.SubmissionLower.RouteStats7039AG5
import ProximityPrize.SubmissionLower.RouteStats7039AG6
import ProximityPrize.SubmissionLower.RouteStats7039AG7
import ProximityPrize.SubmissionLower.RouteStats7039AG8
import ProximityPrize.SubmissionLower.RouteStats7039AG9

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 62000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

namespace block2600_1_2
def book : Nat → BankSpec
  | 0 => ⟨269, 73, 36, 3200000, 2342⟩
  | _ => ⟨269, 73, 36, 3200000, 2342⟩
theorem valid : ∀ i : Fin 1, (book i).D ≤ (book i).A := by decide +kernel
def bonds : List AQInterval := [⟨0, 218, 17, 133669, 267171, 52271829146, 50151021425, 0⟩, ⟨0, 226, 17, 267172, 371472, 0, 0, 0⟩, ⟨0, 228, 15, 371473, 462378, 0, 0, 1⟩, ⟨0, 190, 0, 462379, 6000000, 0, 0, 1⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_73_36,tailRank_73_36)
  | _ => (baseRank_73_36,tailRank_73_36)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_73_36.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (328301, 49983300, 15593243, 9139861878)
  | _ => (328301, 49983300, 15593243, 9139861878)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => scalarA_269_73_36.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_71_35,tailRank_71_35)
  | _ => (baseRank_71_35,tailRank_71_35)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_71_35.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (311022, 47049792, 14374278, 8564997318)
  | _ => (311022, 47049792, 14374278, 8564997318)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 1) (b.w - 2) (b.u - 1)
  | 0, _ => scalarA_268_71_35.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
theorem tested : Rated.checkProfileCanon 1 book 391 2600 hMaxLo (323, 109, 54, 4200000) 1 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)

end block2600_1_2

namespace block2600_2_2
def book : Nat → BankSpec
  | 0 => ⟨269, 73, 36, 3200000, 2342⟩
  | 1 => ⟨259, 70, 34, 3200000, 2329⟩
  | 2 => ⟨191, 55, 25, 3200000, 2246⟩
  | _ => ⟨269, 73, 36, 3200000, 2342⟩
theorem valid : ∀ i : Fin 3, (book i).D ≤ (book i).A := by decide +kernel
def bonds : List AQInterval := [⟨0, 226, 16, 264740, 370483, 37413038197, 35350338360, 0⟩, ⟨0, 226, 15, 370484, 423773, 0, 0, 1⟩, ⟨1, 223, 14, 423774, 513133, 0, 0, 1⟩, ⟨2, 168, 10, 513134, 615727, 0, 0, 1⟩, ⟨2, 174, 10, 615728, 739006, 0, 0, 0⟩, ⟨2, 135, 1, 739007, 6000000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_73_36,tailRank_73_36)
  | 1 => (baseRank_70_34,tailRank_70_34)
  | 2 => (baseRank_55_25,tailRank_55_25)
  | _ => (baseRank_73_36,tailRank_73_36)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_73_36.symm
  | 1, _ => rank_eq_70_34.symm
  | 2, _ => rank_eq_55_25.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (328301, 49983300, 15593243, 9139861878)
  | 1 => (291375, 42692265, 13265280, 7515886035)
  | 2 => (132587, 14430221, 4712500, 1878510751)
  | _ => (328301, 49983300, 15593243, 9139861878)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => scalarA_269_73_36.symm
  | 1, _ => scalarA_259_70_34.symm
  | 2, _ => scalarA_191_55_25.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_71_35,tailRank_71_35)
  | 1 => (baseRank_68_33,tailRank_68_33)
  | 2 => (baseRank_53_24,tailRank_53_24)
  | _ => (baseRank_71_35,tailRank_71_35)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_71_35.symm
  | 1, _ => rank_eq_68_33.symm
  | 2, _ => rank_eq_53_24.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (309690, 46692816, 14311452, 8469327750)
  | 1 => (274176, 39767658, 12129908, 6942401214)
  | 2 => (122625, 13165250, 4200775, 1694369000)
  | _ => (309690, 46692816, 14311452, 8469327750)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 2) (b.w - 2) (b.u - 1)
  | 0, _ => scalarA_267_71_35.symm
  | 1, _ => scalarA_257_68_33.symm
  | 2, _ => scalarA_189_53_24.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
theorem tested : Rated.checkProfileCanon 3 book 391 2600 hMaxLo (323, 109, 54, 4200000) 2 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)

end block2600_2_2

namespace block2600_3_2
def book : Nat → BankSpec
  | 0 => ⟨299, 81, 40, 3200000, 2380⟩
  | 1 => ⟨299, 85, 40, 3200000, 2384⟩
  | 2 => ⟨191, 55, 25, 3200000, 2246⟩
  | _ => ⟨299, 81, 40, 3200000, 2380⟩
theorem valid : ∀ i : Fin 3, (book i).D ≤ (book i).A := by decide +kernel
def bonds : List AQInterval := [⟨0, 262, 17, 395811, 507080, 0, 0, 0⟩, ⟨1, 265, 16, 507081, 578256, 0, 0, 1⟩, ⟨2, 170, 10, 578257, 650707, 0, 0, 0⟩, ⟨2, 175, 10, 650708, 737333, 0, 0, 0⟩, ⟨2, 176, 9, 737334, 869058, 1440751706, 1113579871, 0⟩, ⟨2, 135, 0, 869059, 6000000, 235467768638, 235503938546, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_81_40,tailRank_81_40)
  | 1 => (baseRank_85_40,tailRank_85_40)
  | 2 => (baseRank_55_25,tailRank_55_25)
  | _ => (baseRank_81_40,tailRank_81_40)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_81_40.symm
  | 1, _ => rank_eq_85_40.symm
  | 2, _ => rank_eq_55_25.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (446859, 75607280, 23561839, 15364103020)
  | 1 => (485645, 82625660, 26800265, 16817603450)
  | 2 => (132587, 14430221, 4712500, 1878510751)
  | _ => (446859, 75607280, 23561839, 15364103020)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => scalarA_299_81_40.symm
  | 1, _ => scalarA_299_85_40.symm
  | 2, _ => scalarA_191_55_25.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_79_39,tailRank_79_39)
  | 1 => (baseRank_83_39,tailRank_83_39)
  | 2 => (baseRank_53_24,tailRank_53_24)
  | _ => (baseRank_79_39,tailRank_79_39)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_79_39.symm
  | 1, _ => rank_eq_83_39.symm
  | 2, _ => rank_eq_53_24.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (422300, 70616760, 21722620, 14199463580)
  | 1 => (459900, 77336400, 24786820, 15575916900)
  | 2 => (121875, 13023500, 4174500, 1667578250)
  | _ => (422300, 70616760, 21722620, 14199463580)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 3) (b.w - 2) (b.u - 1)
  | 0, _ => scalarA_296_79_39.symm
  | 1, _ => scalarA_296_83_39.symm
  | 2, _ => scalarA_188_53_24.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
theorem tested : Rated.checkProfileCanon 3 book 391 2600 hMaxLo (323, 109, 54, 4200000) 3 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)

end block2600_3_2

namespace block2600_9_2
def book : Nat → BankSpec
  | 0 => ⟨274, 91, 42, 2000000, 965⟩
  | 1 => ⟨191, 71, 32, 3200000, 2262⟩
  | _ => ⟨274, 91, 42, 2000000, 965⟩
theorem valid : ∀ i : Fin 2, (book i).D ≤ (book i).A := by decide +kernel
def bonds : List AQInterval := [⟨0, 281, 12, 1182237, 1225882, 4735295101, 2311620613, 0⟩, ⟨1, 195, 8, 1225883, 1367723, 21695833016, 21132825150, 0⟩, ⟨1, 195, 7, 1367724, 1620210, 36562302521, 35552409199, 0⟩, ⟨1, 196, 6, 1620211, 1995215, 25806655348, 25338195407, 0⟩, ⟨1, 169, 2, 1995216, 6000000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_91_42,tailRank_91_42)
  | 1 => (baseRank_71_32,tailRank_71_32)
  | _ => (baseRank_91_42,tailRank_91_42)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_91_42.symm
  | 1, _ => rank_eq_71_32.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (493425, 78435225, 28994427, 14722882875)
  | 1 => (206580, 23247400, 9406804, 3060776620)
  | _ => (493425, 78435225, 28994427, 14722882875)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => scalarA_274_91_42.symm
  | 1, _ => scalarA_191_71_32.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_89_41,tailRank_89_41)
  | 1 => (baseRank_69_31,tailRank_69_31)
  | _ => (baseRank_89_41,tailRank_89_41)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_89_41.symm
  | 1, _ => rank_eq_69_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (455847, 70185346, 26182569, 12748712494)
  | 1 => (185328, 19929520, 8191712, 2503252544)
  | _ => (455847, 70185346, 26182569, 12748712494)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 2) (b.u - 1)
  | 0, _ => scalarA_265_89_41.symm
  | 1, _ => scalarA_182_69_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
theorem tested : Rated.checkProfileCanon 2 book 391 2600 hMaxLo (323, 109, 54, 4200000) 9 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)

end block2600_9_2

namespace block2600_10_2
def book : Nat → BankSpec
  | 0 => ⟨191, 71, 32, 3200000, 2262⟩
  | _ => ⟨191, 71, 32, 3200000, 2262⟩
theorem valid : ∀ i : Fin 1, (book i).D ≤ (book i).A := by decide +kernel
def bonds : List AQInterval := [⟨0, 203, 8, 1313308, 1534782, 0, 0, 0⟩, ⟨0, 203, 7, 1534783, 1830260, 1741641178, 1196719115, 0⟩, ⟨0, 179, 4, 1830261, 2317342, 103846901659, 103422980447, 0⟩, ⟨0, 170, 2, 2317343, 6000000, 0, 0, 0⟩]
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
theorem tested : Rated.checkProfileCanon 1 book 391 2600 hMaxLo (323, 109, 54, 4200000) 10 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)

end block2600_10_2

namespace block2600_11_2
def book : Nat → BankSpec
  | 0 => ⟨191, 71, 32, 3200000, 2262⟩
  | _ => ⟨191, 71, 32, 3200000, 2262⟩
theorem valid : ∀ i : Fin 1, (book i).D ≤ (book i).A := by decide +kernel
def bonds : List AQInterval := [⟨0, 200, 7, 1444379, 1741198, 5332448055, 4780400537, 0⟩, ⟨0, 201, 6, 1741199, 2137599, 1932305748, 1463964723, 0⟩, ⟨0, 149, 1, 2137600, 5551206, 274617342113, 274525288026, 0⟩, ⟨0, 312, 5, 5551207, 6000000, 0, 0, 0⟩]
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
theorem tested : Rated.checkProfileCanon 1 book 391 2600 hMaxLo (323, 109, 54, 4200000) 11 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)

end block2600_11_2

end Koala7000.Anchor25QCert
