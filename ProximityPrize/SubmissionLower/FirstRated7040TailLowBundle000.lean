import ProximityPrize.SubmissionLower.FirstRated7040TailLowCacheBundle000
import ProximityPrize.SubmissionLower.FirstRated7040TailLowCacheBundle001
import ProximityPrize.SubmissionLower.FirstRated7040TailLowCore
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle000
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle001
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle002
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle003
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle004
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle005

section BundlePiece0

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.TailLow7040

open Koala7000.Anchor25QCert.UpperLow7040
namespace R2

namespace p1
private def book : Nat → BankSpec
  | 0 => ⟨269, 73, 36, 3200000, 3013⟩
  | 1 => ⟨269, 73, 36, 3200000, 10785⟩
  | 2 => ⟨269, 73, 36, 3200000, 16012⟩
  | 3 => ⟨269, 73, 36, 3200000, 2342⟩
  | _ => ⟨269, 73, 36, 3200000, 3013⟩
private def bonds : List AQInterval := [⟨0, 218, 17, 133669, 267171, 55287218883, 53064655671, 0⟩, ⟨1, 226, 17, 267172, 371472, 1452068716, 0, 0⟩, ⟨2, 228, 15, 371473, 462378, 0, 0, 1⟩, ⟨3, 190, 0, 462379, 6000000, 0, 0, 1⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_73_36, tailRank_73_36)
  | 1 => (baseRank_73_36, tailRank_73_36)
  | 2 => (baseRank_73_36, tailRank_73_36)
  | 3 => (baseRank_73_36, tailRank_73_36)
  | _ => (baseRank_73_36, tailRank_73_36)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_73_36.symm
  | 1, _ => rank_eq_73_36.symm
  | 2, _ => rank_eq_73_36.symm
  | 3, _ => rank_eq_73_36.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (328301, 49983300, 15593243, 9139861878)
  | 1 => (328301, 49983300, 15593243, 9139861878)
  | 2 => (328301, 49983300, 15593243, 9139861878)
  | 3 => (328301, 49983300, 15593243, 9139861878)
  | _ => (328301, 49983300, 15593243, 9139861878)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_269_73_36.symm
  | 1, _ => groupStats_269_73_36.symm
  | 2, _ => groupStats_269_73_36.symm
  | 3, _ => groupStats_269_73_36.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_71_35, tailRank_71_35)
  | 1 => (baseRank_71_35, tailRank_71_35)
  | 2 => (baseRank_71_35, tailRank_71_35)
  | 3 => (baseRank_71_35, tailRank_71_35)
  | _ => (baseRank_71_35, tailRank_71_35)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_71_35.symm
  | 1, _ => rank_eq_71_35.symm
  | 2, _ => rank_eq_71_35.symm
  | 3, _ => rank_eq_71_35.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (311022, 47049792, 14374278, 8564997318)
  | 1 => (311022, 47049792, 14374278, 8564997318)
  | 2 => (311022, 47049792, 14374278, 8564997318)
  | 3 => (311022, 47049792, 14374278, 8564997318)
  | _ => (311022, 47049792, 14374278, 8564997318)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 1) (b.w - 2) (b.u - 1)
  | 0, _ => groupStats_268_71_35.symm
  | 1, _ => groupStats_268_71_35.symm
  | 2, _ => groupStats_268_71_35.symm
  | 3, _ => groupStats_268_71_35.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 391 2600 6000000 (323, 109, 54, 4200000) 1 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 1 2 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p1

namespace p2
private def book : Nat → BankSpec
  | 0 => ⟨269, 73, 36, 3200000, 23847⟩
  | 1 => ⟨269, 73, 36, 3200000, 10790⟩
  | 2 => ⟨259, 70, 34, 3200000, 4974⟩
  | 3 => ⟨191, 55, 25, 3200000, 53404⟩
  | 4 => ⟨191, 55, 25, 3200000, 53402⟩
  | 5 => ⟨191, 55, 25, 3200000, 2246⟩
  | _ => ⟨269, 73, 36, 3200000, 23847⟩
private def bonds : List AQInterval := [⟨0, 221, 16, 264740, 370483, 38119547184, 36029449374, 0⟩, ⟨1, 226, 15, 370484, 423773, 0, 0, 1⟩, ⟨2, 223, 14, 423774, 513133, 0, 0, 1⟩, ⟨3, 168, 10, 513134, 615727, 0, 0, 1⟩, ⟨4, 174, 10, 615728, 739006, 2363897385, 2005265847, 0⟩, ⟨5, 135, 1, 739007, 6000000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_73_36, tailRank_73_36)
  | 1 => (baseRank_73_36, tailRank_73_36)
  | 2 => (baseRank_70_34, tailRank_70_34)
  | 3 => (baseRank_55_25, tailRank_55_25)
  | 4 => (baseRank_55_25, tailRank_55_25)
  | 5 => (baseRank_55_25, tailRank_55_25)
  | _ => (baseRank_73_36, tailRank_73_36)
private theorem hyT : ∀ i, i < 6 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_73_36.symm
  | 1, _ => rank_eq_73_36.symm
  | 2, _ => rank_eq_70_34.symm
  | 3, _ => rank_eq_55_25.symm
  | 4, _ => rank_eq_55_25.symm
  | 5, _ => rank_eq_55_25.symm
  | k + 6, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (328301, 49983300, 15593243, 9139861878)
  | 1 => (328301, 49983300, 15593243, 9139861878)
  | 2 => (291375, 42692265, 13265280, 7515886035)
  | 3 => (132587, 14430221, 4712500, 1878510751)
  | 4 => (132587, 14430221, 4712500, 1878510751)
  | 5 => (132587, 14430221, 4712500, 1878510751)
  | _ => (328301, 49983300, 15593243, 9139861878)
private theorem hyS : ∀ i, i < 6 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_269_73_36.symm
  | 1, _ => groupStats_269_73_36.symm
  | 2, _ => groupStats_259_70_34.symm
  | 3, _ => groupStats_191_55_25.symm
  | 4, _ => groupStats_191_55_25.symm
  | 5, _ => groupStats_191_55_25.symm
  | k + 6, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_71_35, tailRank_71_35)
  | 1 => (baseRank_71_35, tailRank_71_35)
  | 2 => (baseRank_68_33, tailRank_68_33)
  | 3 => (baseRank_53_24, tailRank_53_24)
  | 4 => (baseRank_53_24, tailRank_53_24)
  | 5 => (baseRank_53_24, tailRank_53_24)
  | _ => (baseRank_71_35, tailRank_71_35)
private theorem hpT : ∀ i, decide (i < 6) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_71_35.symm
  | 1, _ => rank_eq_71_35.symm
  | 2, _ => rank_eq_68_33.symm
  | 3, _ => rank_eq_53_24.symm
  | 4, _ => rank_eq_53_24.symm
  | 5, _ => rank_eq_53_24.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (309690, 46692816, 14311452, 8469327750)
  | 1 => (309690, 46692816, 14311452, 8469327750)
  | 2 => (274176, 39767658, 12129908, 6942401214)
  | 3 => (122625, 13165250, 4200775, 1694369000)
  | 4 => (122625, 13165250, 4200775, 1694369000)
  | 5 => (122625, 13165250, 4200775, 1694369000)
  | _ => (309690, 46692816, 14311452, 8469327750)
private theorem hpS : ∀ i, decide (i < 6) = true → pS i = let b := book i; statsWU (b.D - 2) (b.w - 2) (b.u - 1)
  | 0, _ => groupStats_267_71_35.symm
  | 1, _ => groupStats_267_71_35.symm
  | 2, _ => groupStats_257_68_33.symm
  | 3, _ => groupStats_189_53_24.symm
  | 4, _ => groupStats_189_53_24.symm
  | 5, _ => groupStats_189_53_24.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 6 book 391 2600 6000000 (323, 109, 54, 4200000) 2 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 6)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 2 2 1 :=
  ⟨6, book, bonds, by decide +kernel, tested⟩
end p2

namespace p3
private def book : Nat → BankSpec
  | 0 => ⟨299, 81, 40, 3200000, 5013⟩
  | 1 => ⟨299, 85, 40, 3200000, 10809⟩
  | 2 => ⟨191, 55, 25, 3200000, 10746⟩
  | 3 => ⟨191, 55, 25, 3200000, 35686⟩
  | 4 => ⟨191, 55, 25, 3200000, 7245⟩
  | 5 => ⟨191, 55, 25, 3200000, 2246⟩
  | _ => ⟨299, 81, 40, 3200000, 5013⟩
private def bonds : List AQInterval := [⟨0, 257, 17, 395811, 507080, 0, 0, 0⟩, ⟨1, 265, 16, 507081, 578256, 0, 0, 1⟩, ⟨2, 170, 10, 578257, 650707, 0, 0, 0⟩, ⟨3, 175, 10, 650708, 737333, 3000689379, 2638800456, 0⟩, ⟨4, 176, 9, 737334, 869058, 1442412951, 1129775451, 0⟩, ⟨5, 135, 0, 869059, 6000000, 250800000000, 250768885125, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_81_40, tailRank_81_40)
  | 1 => (baseRank_85_40, tailRank_85_40)
  | 2 => (baseRank_55_25, tailRank_55_25)
  | 3 => (baseRank_55_25, tailRank_55_25)
  | 4 => (baseRank_55_25, tailRank_55_25)
  | 5 => (baseRank_55_25, tailRank_55_25)
  | _ => (baseRank_81_40, tailRank_81_40)
private theorem hyT : ∀ i, i < 6 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_81_40.symm
  | 1, _ => rank_eq_85_40.symm
  | 2, _ => rank_eq_55_25.symm
  | 3, _ => rank_eq_55_25.symm
  | 4, _ => rank_eq_55_25.symm
  | 5, _ => rank_eq_55_25.symm
  | k + 6, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (446859, 75607280, 23561839, 15364103020)
  | 1 => (485645, 82625660, 26800265, 16817603450)
  | 2 => (132587, 14430221, 4712500, 1878510751)
  | 3 => (132587, 14430221, 4712500, 1878510751)
  | 4 => (132587, 14430221, 4712500, 1878510751)
  | 5 => (132587, 14430221, 4712500, 1878510751)
  | _ => (446859, 75607280, 23561839, 15364103020)
private theorem hyS : ∀ i, i < 6 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_299_81_40.symm
  | 1, _ => groupStats_299_85_40.symm
  | 2, _ => groupStats_191_55_25.symm
  | 3, _ => groupStats_191_55_25.symm
  | 4, _ => groupStats_191_55_25.symm
  | 5, _ => groupStats_191_55_25.symm
  | k + 6, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_79_39, tailRank_79_39)
  | 1 => (baseRank_83_39, tailRank_83_39)
  | 2 => (baseRank_53_24, tailRank_53_24)
  | 3 => (baseRank_53_24, tailRank_53_24)
  | 4 => (baseRank_53_24, tailRank_53_24)
  | 5 => (baseRank_53_24, tailRank_53_24)
  | _ => (baseRank_79_39, tailRank_79_39)
private theorem hpT : ∀ i, decide (i < 6) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_79_39.symm
  | 1, _ => rank_eq_83_39.symm
  | 2, _ => rank_eq_53_24.symm
  | 3, _ => rank_eq_53_24.symm
  | 4, _ => rank_eq_53_24.symm
  | 5, _ => rank_eq_53_24.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (422300, 70616760, 21722620, 14199463580)
  | 1 => (459900, 77336400, 24786820, 15575916900)
  | 2 => (121875, 13023500, 4174500, 1667578250)
  | 3 => (121875, 13023500, 4174500, 1667578250)
  | 4 => (121875, 13023500, 4174500, 1667578250)
  | 5 => (121875, 13023500, 4174500, 1667578250)
  | _ => (422300, 70616760, 21722620, 14199463580)
private theorem hpS : ∀ i, decide (i < 6) = true → pS i = let b := book i; statsWU (b.D - 3) (b.w - 2) (b.u - 1)
  | 0, _ => groupStats_296_79_39.symm
  | 1, _ => groupStats_296_83_39.symm
  | 2, _ => groupStats_188_53_24.symm
  | 3, _ => groupStats_188_53_24.symm
  | 4, _ => groupStats_188_53_24.symm
  | 5, _ => groupStats_188_53_24.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 6 book 391 2600 6000000 (323, 109, 54, 4200000) 3 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 6)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 3 2 1 :=
  ⟨6, book, bonds, by decide +kernel, tested⟩
end p3

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨274, 91, 42, 2000000, 2427⟩
  | 1 => ⟨191, 71, 32, 3200000, 7260⟩
  | 2 => ⟨191, 71, 32, 3200000, 35693⟩
  | 3 => ⟨191, 71, 32, 3200000, 79982⟩
  | 4 => ⟨191, 71, 32, 3200000, 2262⟩
  | _ => ⟨274, 91, 42, 2000000, 2427⟩
private def bonds : List AQInterval := [⟨0, 278, 12, 1182237, 1225882, 0, 0, 0⟩, ⟨1, 195, 8, 1225883, 1367723, 30238866195, 29784993960, 0⟩, ⟨2, 195, 7, 1367724, 1620210, 46856612160, 46458626409, 0⟩, ⟨3, 196, 6, 1620211, 1995215, 35800779231, 35470492302, 0⟩, ⟨4, 169, 2, 1995216, 6000000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_91_42, tailRank_91_42)
  | 1 => (baseRank_71_32, tailRank_71_32)
  | 2 => (baseRank_71_32, tailRank_71_32)
  | 3 => (baseRank_71_32, tailRank_71_32)
  | 4 => (baseRank_71_32, tailRank_71_32)
  | _ => (baseRank_91_42, tailRank_91_42)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_91_42.symm
  | 1, _ => rank_eq_71_32.symm
  | 2, _ => rank_eq_71_32.symm
  | 3, _ => rank_eq_71_32.symm
  | 4, _ => rank_eq_71_32.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (493425, 78435225, 28994427, 14722882875)
  | 1 => (206580, 23247400, 9406804, 3060776620)
  | 2 => (206580, 23247400, 9406804, 3060776620)
  | 3 => (206580, 23247400, 9406804, 3060776620)
  | 4 => (206580, 23247400, 9406804, 3060776620)
  | _ => (493425, 78435225, 28994427, 14722882875)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_274_91_42.symm
  | 1, _ => groupStats_191_71_32.symm
  | 2, _ => groupStats_191_71_32.symm
  | 3, _ => groupStats_191_71_32.symm
  | 4, _ => groupStats_191_71_32.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_89_41, tailRank_89_41)
  | 1 => (baseRank_69_31, tailRank_69_31)
  | 2 => (baseRank_69_31, tailRank_69_31)
  | 3 => (baseRank_69_31, tailRank_69_31)
  | 4 => (baseRank_69_31, tailRank_69_31)
  | _ => (baseRank_89_41, tailRank_89_41)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_89_41.symm
  | 1, _ => rank_eq_69_31.symm
  | 2, _ => rank_eq_69_31.symm
  | 3, _ => rank_eq_69_31.symm
  | 4, _ => rank_eq_69_31.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (455847, 70185346, 26182569, 12748712494)
  | 1 => (185328, 19929520, 8191712, 2503252544)
  | 2 => (185328, 19929520, 8191712, 2503252544)
  | 3 => (185328, 19929520, 8191712, 2503252544)
  | 4 => (185328, 19929520, 8191712, 2503252544)
  | _ => (455847, 70185346, 26182569, 12748712494)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 2) (b.u - 1)
  | 0, _ => groupStats_265_89_41.symm
  | 1, _ => groupStats_182_69_31.symm
  | 2, _ => groupStats_182_69_31.symm
  | 3, _ => groupStats_182_69_31.symm
  | 4, _ => groupStats_182_69_31.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 391 2600 6000000 (323, 109, 54, 4200000) 9 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 9 2 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨191, 71, 32, 3200000, 4925⟩
  | 1 => ⟨191, 71, 32, 3200000, 53402⟩
  | 2 => ⟨191, 71, 32, 3200000, 119879⟩
  | 3 => ⟨191, 71, 32, 3200000, 2262⟩
  | _ => ⟨191, 71, 32, 3200000, 4925⟩
private def bonds : List AQInterval := [⟨0, 203, 8, 1313308, 1534782, 0, 0, 0⟩, ⟨1, 203, 7, 1534783, 1830260, 17064603624, 16666925151, 0⟩, ⟨2, 179, 4, 1830261, 2317342, 124476262850, 124247571397, 0⟩, ⟨3, 170, 2, 2317343, 6000000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_71_32, tailRank_71_32)
  | 1 => (baseRank_71_32, tailRank_71_32)
  | 2 => (baseRank_71_32, tailRank_71_32)
  | 3 => (baseRank_71_32, tailRank_71_32)
  | _ => (baseRank_71_32, tailRank_71_32)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_71_32.symm
  | 1, _ => rank_eq_71_32.symm
  | 2, _ => rank_eq_71_32.symm
  | 3, _ => rank_eq_71_32.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (206580, 23247400, 9406804, 3060776620)
  | 1 => (206580, 23247400, 9406804, 3060776620)
  | 2 => (206580, 23247400, 9406804, 3060776620)
  | 3 => (206580, 23247400, 9406804, 3060776620)
  | _ => (206580, 23247400, 9406804, 3060776620)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_191_71_32.symm
  | 1, _ => groupStats_191_71_32.symm
  | 2, _ => groupStats_191_71_32.symm
  | 3, _ => groupStats_191_71_32.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_69_31, tailRank_69_31)
  | 1 => (baseRank_69_31, tailRank_69_31)
  | 2 => (baseRank_69_31, tailRank_69_31)
  | 3 => (baseRank_69_31, tailRank_69_31)
  | _ => (baseRank_69_31, tailRank_69_31)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_69_31.symm
  | 1, _ => rank_eq_69_31.symm
  | 2, _ => rank_eq_69_31.symm
  | 3, _ => rank_eq_69_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (184080, 19702384, 8134768, 2461913792)
  | 1 => (184080, 19702384, 8134768, 2461913792)
  | 2 => (184080, 19702384, 8134768, 2461913792)
  | 3 => (184080, 19702384, 8134768, 2461913792)
  | _ => (184080, 19702384, 8134768, 2461913792)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 2) (b.u - 1)
  | 0, _ => groupStats_181_69_31.symm
  | 1, _ => groupStats_181_69_31.symm
  | 2, _ => groupStats_181_69_31.symm
  | 3, _ => groupStats_181_69_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 391 2600 6000000 (323, 109, 54, 4200000) 10 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 2 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨191, 71, 32, 3200000, 16005⟩
  | 1 => ⟨191, 71, 32, 3200000, 119833⟩
  | 2 => ⟨191, 71, 32, 3200000, 269426⟩
  | 3 => ⟨191, 71, 32, 3200000, 2262⟩
  | _ => ⟨191, 71, 32, 3200000, 16005⟩
private def bonds : List AQInterval := [⟨0, 200, 7, 1444379, 1741198, 8447029398, 8060652324, 0⟩, ⟨1, 201, 6, 1741199, 2137599, 45119142296, 44773036108, 0⟩, ⟨2, 149, 1, 2137600, 5551206, 301487865078, 301396897689, 0⟩, ⟨3, 312, 5, 5551207, 6000000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_71_32, tailRank_71_32)
  | 1 => (baseRank_71_32, tailRank_71_32)
  | 2 => (baseRank_71_32, tailRank_71_32)
  | 3 => (baseRank_71_32, tailRank_71_32)
  | _ => (baseRank_71_32, tailRank_71_32)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_71_32.symm
  | 1, _ => rank_eq_71_32.symm
  | 2, _ => rank_eq_71_32.symm
  | 3, _ => rank_eq_71_32.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (206580, 23247400, 9406804, 3060776620)
  | 1 => (206580, 23247400, 9406804, 3060776620)
  | 2 => (206580, 23247400, 9406804, 3060776620)
  | 3 => (206580, 23247400, 9406804, 3060776620)
  | _ => (206580, 23247400, 9406804, 3060776620)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_191_71_32.symm
  | 1, _ => groupStats_191_71_32.symm
  | 2, _ => groupStats_191_71_32.symm
  | 3, _ => groupStats_191_71_32.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_69_31, tailRank_69_31)
  | 1 => (baseRank_69_31, tailRank_69_31)
  | 2 => (baseRank_69_31, tailRank_69_31)
  | 3 => (baseRank_69_31, tailRank_69_31)
  | _ => (baseRank_69_31, tailRank_69_31)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_69_31.symm
  | 1, _ => rank_eq_69_31.symm
  | 2, _ => rank_eq_69_31.symm
  | 3, _ => rank_eq_69_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (182832, 19476496, 8077824, 2421028064)
  | 1 => (182832, 19476496, 8077824, 2421028064)
  | 2 => (182832, 19476496, 8077824, 2421028064)
  | 3 => (182832, 19476496, 8077824, 2421028064)
  | _ => (182832, 19476496, 8077824, 2421028064)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 2) (b.u - 1)
  | 0, _ => groupStats_180_69_31.symm
  | 1, _ => groupStats_180_69_31.symm
  | 2, _ => groupStats_180_69_31.symm
  | 3, _ => groupStats_180_69_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 391 2600 6000000 (323, 109, 54, 4200000) 11 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 2 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p11

end R2

end Koala7000.Anchor25QCert.TailLow7040

end BundlePiece0

section BundlePiece1

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.TailLow7040

open Koala7000.Anchor25QCert.UpperLow7040
namespace R3

namespace p5
private def book : Nat → BankSpec
  | 0 => ⟨269, 76, 37, 3200000, 2934⟩
  | 1 => ⟨259, 70, 34, 3200000, 23873⟩
  | 2 => ⟨269, 77, 38, 3200000, 23854⟩
  | 3 => ⟨191, 55, 25, 3200000, 53407⟩
  | 4 => ⟨191, 66, 30, 3200000, 119861⟩
  | 5 => ⟨191, 66, 30, 3200000, 2257⟩
  | _ => ⟨269, 76, 37, 3200000, 2934⟩
private def bonds : List AQInterval := [⟨0, 235, 10, 655352, 770624, 24255673600, 22852683143, 0⟩, ⟨1, 217, 9, 770625, 903902, 0, 0, 0⟩, ⟨2, 241, 9, 903903, 1024569, 11677844870, 10820809210, 0⟩, ⟨3, 173, 6, 1024570, 1210378, 21641053598, 21421447093, 0⟩, ⟨4, 180, 6, 1210379, 1472963, 47832855123, 47531204598, 0⟩, ⟨5, 137, 1, 1472964, 6000000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_76_37, tailRank_76_37)
  | 1 => (baseRank_70_34, tailRank_70_34)
  | 2 => (baseRank_77_38, tailRank_77_38)
  | 3 => (baseRank_55_25, tailRank_55_25)
  | 4 => (baseRank_66_30, tailRank_66_30)
  | 5 => (baseRank_66_30, tailRank_66_30)
  | _ => (baseRank_76_37, tailRank_76_37)
private theorem hyT : ∀ i, i < 6 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_76_37.symm
  | 1, _ => rank_eq_70_34.symm
  | 2, _ => rank_eq_77_38.symm
  | 3, _ => rank_eq_55_25.symm
  | 4, _ => rank_eq_66_30.symm
  | 5, _ => rank_eq_66_30.symm
  | k + 6, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (352640, 53937580, 17418592, 9876220900)
  | 1 => (291375, 42692265, 13265280, 7515886035)
  | 2 => (361140, 55322540, 18072860, 10134431840)
  | 3 => (132587, 14430221, 4712500, 1878510751)
  | 4 => (182373, 20314517, 7742746, 2664654197)
  | 5 => (182373, 20314517, 7742746, 2664654197)
  | _ => (352640, 53937580, 17418592, 9876220900)
private theorem hyS : ∀ i, i < 6 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_269_76_37.symm
  | 1, _ => groupStats_259_70_34.symm
  | 2, _ => groupStats_269_77_38.symm
  | 3, _ => groupStats_191_55_25.symm
  | 4, _ => groupStats_191_66_30.symm
  | 5, _ => groupStats_191_66_30.symm
  | k + 6, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_73_36, tailRank_73_36)
  | 1 => (baseRank_67_33, tailRank_67_33)
  | 2 => (baseRank_74_37, tailRank_74_37)
  | 3 => (baseRank_52_24, tailRank_52_24)
  | 4 => (baseRank_63_29, tailRank_63_29)
  | 5 => (baseRank_63_29, tailRank_63_29)
  | _ => (baseRank_73_36, tailRank_73_36)
private theorem hpT : ∀ i, decide (i < 6) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => rank_eq_73_36.symm
  | 1, _ => rank_eq_67_33.symm
  | 2, _ => rank_eq_74_37.symm
  | 3, _ => rank_eq_52_24.symm
  | 4, _ => rank_eq_63_29.symm
  | 5, _ => rank_eq_63_29.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (321271, 48106290, 15252288, 8638686148)
  | 1 => (263585, 37772385, 11493615, 6516602435)
  | 2 => (329232, 49375775, 15841402, 8870716903)
  | 3 => (116725, 12328625, 3928500, 1561392625)
  | 4 => (163275, 17663275, 6625915, 2254212275)
  | 5 => (163275, 17663275, 6625915, 2254212275)
  | _ => (321271, 48106290, 15252288, 8638686148)
private theorem hpS : ∀ i, decide (i < 6) = true → pS i = let b := book i; statsWU (b.D - 5) (b.w - 3) (b.u - 1)
  | 0, _ => groupStats_264_73_36.symm
  | 1, _ => groupStats_254_67_33.symm
  | 2, _ => groupStats_264_74_37.symm
  | 3, _ => groupStats_186_52_24.symm
  | 4, _ => groupStats_186_63_29.symm
  | 5, _ => groupStats_186_63_29.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 6 book 391 2600 6000000 (323, 109, 54, 4200000) 5 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 6)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 5 3 1 :=
  ⟨6, book, bonds, by decide +kernel, tested⟩
end p5

namespace p6
private def book : Nat → BankSpec
  | 0 => ⟨301, 93, 43, 4200000, 1307⟩
  | 1 => ⟨274, 78, 36, 3200000, 7316⟩
  | 2 => ⟨259, 74, 36, 3200000, 7305⟩
  | 3 => ⟨269, 77, 38, 3200000, 7311⟩
  | 4 => ⟨269, 77, 38, 3200000, 23854⟩
  | 5 => ⟨217, 63, 28, 3200000, 10762⟩
  | 6 => ⟨191, 60, 27, 3200000, 53407⟩
  | 7 => ⟨191, 71, 32, 3200000, 53423⟩
  | 8 => ⟨191, 71, 32, 3200000, 2262⟩
  | _ => ⟨301, 93, 43, 4200000, 1307⟩
private def bonds : List AQInterval := [⟨0, 277, 12, 786423, 854070, 1141837099, 0, 0⟩, ⟨1, 244, 10, 854071, 902563, 11690246550, 10675076262, 0⟩, ⟨2, 228, 9, 902564, 918326, 0, 0, 0⟩, ⟨3, 240, 9, 918327, 979471, 10378658904, 9527355924, 0⟩, ⟨4, 245, 9, 979472, 1083991, 16976988805, 16097037908, 0⟩, ⟨5, 200, 7, 1083992, 1237018, 0, 0, 0⟩, ⟨6, 181, 6, 1237019, 1472697, 25343358075, 25085369610, 0⟩, ⟨7, 163, 3, 1472698, 2199436, 189449195240, 189265001929, 0⟩, ⟨8, 210, 3, 2199437, 6000000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_93_43, tailRank_93_43)
  | 1 => (baseRank_78_36, tailRank_78_36)
  | 2 => (baseRank_74_36, tailRank_74_36)
  | 3 => (baseRank_77_38, tailRank_77_38)
  | 4 => (baseRank_77_38, tailRank_77_38)
  | 5 => (baseRank_63_28, tailRank_63_28)
  | 6 => (baseRank_60_27, tailRank_60_27)
  | 7 => (baseRank_71_32, tailRank_71_32)
  | 8 => (baseRank_71_32, tailRank_71_32)
  | _ => (baseRank_93_43, tailRank_93_43)
private theorem hyT : ∀ i, i < 9 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_93_43.symm
  | 1, _ => rank_eq_78_36.symm
  | 2, _ => rank_eq_74_36.symm
  | 3, _ => rank_eq_77_38.symm
  | 4, _ => rank_eq_77_38.symm
  | 5, _ => rank_eq_63_28.symm
  | 6, _ => rank_eq_60_27.symm
  | 7, _ => rank_eq_71_32.symm
  | 8, _ => rank_eq_71_32.symm
  | k + 9, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (573342, 99194150, 34513666, 20388592048)
  | 1 => (375476, 58548800, 18984848, 10922514108)
  | 2 => (321789, 47451131, 15469885, 8369284079)
  | 3 => (361140, 55322540, 18072860, 10134431840)
  | 4 => (361140, 55322540, 18072860, 10134431840)
  | 5 => (194706, 24099348, 7916188, 3564468474)
  | 6 => (154224, 16964878, 5963048, 2215853066)
  | 7 => (206580, 23247400, 9406804, 3060776620)
  | 8 => (206580, 23247400, 9406804, 3060776620)
  | _ => (573342, 99194150, 34513666, 20388592048)
private theorem hyS : ∀ i, i < 9 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_301_93_43.symm
  | 1, _ => groupStats_274_78_36.symm
  | 2, _ => groupStats_259_74_36.symm
  | 3, _ => groupStats_269_77_38.symm
  | 4, _ => groupStats_269_77_38.symm
  | 5, _ => groupStats_217_63_28.symm
  | 6, _ => groupStats_191_60_27.symm
  | 7, _ => groupStats_191_71_32.symm
  | 8, _ => groupStats_191_71_32.symm
  | k + 9, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_90_42, tailRank_90_42)
  | 1 => (baseRank_75_35, tailRank_75_35)
  | 2 => (baseRank_71_35, tailRank_71_35)
  | 3 => (baseRank_74_37, tailRank_74_37)
  | 4 => (baseRank_74_37, tailRank_74_37)
  | 5 => (baseRank_60_27, tailRank_60_27)
  | 6 => (baseRank_57_26, tailRank_57_26)
  | 7 => (baseRank_68_31, tailRank_68_31)
  | 8 => (baseRank_68_31, tailRank_68_31)
  | _ => (baseRank_90_42, tailRank_90_42)
private theorem hpT : ∀ i, decide (i < 9) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => rank_eq_90_42.symm
  | 1, _ => rank_eq_75_35.symm
  | 2, _ => rank_eq_71_35.symm
  | 3, _ => rank_eq_74_37.symm
  | 4, _ => rank_eq_74_37.symm
  | 5, _ => rank_eq_60_27.symm
  | 6, _ => rank_eq_57_26.symm
  | 7, _ => rank_eq_68_31.symm
  | 8, _ => rank_eq_68_31.symm
  | k + 9, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (528857, 89532751, 30834440, 18027274979)
  | 1 => (341694, 52010796, 16628490, 9485041434)
  | 2 => (291042, 41835012, 13431888, 7203566778)
  | 3 => (327788, 48994559, 15770399, 8770075879)
  | 4 => (327788, 48994559, 15770399, 8770075879)
  | 5 => (173264, 20801438, 6718208, 2989552986)
  | 6 => (136080, 14463504, 5005278, 1828469664)
  | 7 => (184832, 20114160, 8069984, 2563658448)
  | 8 => (184832, 20114160, 8069984, 2563658448)
  | _ => (528857, 89532751, 30834440, 18027274979)
private theorem hpS : ∀ i, decide (i < 9) = true → pS i = let b := book i; statsWU (b.D - 6) (b.w - 3) (b.u - 1)
  | 0, _ => groupStats_295_90_42.symm
  | 1, _ => groupStats_268_75_35.symm
  | 2, _ => groupStats_253_71_35.symm
  | 3, _ => groupStats_263_74_37.symm
  | 4, _ => groupStats_263_74_37.symm
  | 5, _ => groupStats_211_60_27.symm
  | 6, _ => groupStats_185_57_26.symm
  | 7, _ => groupStats_185_68_31.symm
  | 8, _ => groupStats_185_68_31.symm
  | k + 9, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 9 book 391 2600 6000000 (323, 109, 54, 4200000) 6 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 9)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 6 3 1 :=
  ⟨9, book, bonds, by decide +kernel, tested⟩
end p6

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1039⟩
  | 1 => ⟨305, 100, 47, 3200000, 5036⟩
  | 2 => ⟨191, 71, 32, 3200000, 16012⟩
  | 3 => ⟨191, 71, 32, 3200000, 16010⟩
  | 4 => ⟨191, 71, 32, 3200000, 179662⟩
  | 5 => ⟨191, 71, 32, 3200000, 2262⟩
  | _ => ⟨323, 109, 54, 4200000, 1039⟩
private def bonds : List AQInterval := [⟨0, 323, 11, 1310707, 1405323, 0, 0, 0⟩, ⟨1, 302, 10, 1405324, 1469594, 30347406694, 28520098667, 0⟩, ⟨2, 188, 6, 1469595, 1655419, 3122394306, 2802146316, 0⟩, ⟨3, 186, 5, 1655420, 1977313, 45077719139, 44801824783, 0⟩, ⟨4, 184, 4, 1977314, 2513015, 71362657811, 71138555281, 0⟩, ⟨5, 174, 2, 2513016, 6000000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_100_47, tailRank_100_47)
  | 2 => (baseRank_71_32, tailRank_71_32)
  | 3 => (baseRank_71_32, tailRank_71_32)
  | 4 => (baseRank_71_32, tailRank_71_32)
  | 5 => (baseRank_71_32, tailRank_71_32)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 6 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_100_47.symm
  | 2, _ => rank_eq_71_32.symm
  | 3, _ => rank_eq_71_32.symm
  | 4, _ => rank_eq_71_32.symm
  | 5, _ => rank_eq_71_32.symm
  | k + 6, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (663552, 117216936, 42927440, 24474067704)
  | 2 => (206580, 23247400, 9406804, 3060776620)
  | 3 => (206580, 23247400, 9406804, 3060776620)
  | 4 => (206580, 23247400, 9406804, 3060776620)
  | 5 => (206580, 23247400, 9406804, 3060776620)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 6 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_305_100_47.symm
  | 2, _ => groupStats_191_71_32.symm
  | 3, _ => groupStats_191_71_32.symm
  | 4, _ => groupStats_191_71_32.symm
  | 5, _ => groupStats_191_71_32.symm
  | k + 6, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_106_53, tailRank_106_53)
  | 1 => (baseRank_97_46, tailRank_97_46)
  | 2 => (baseRank_68_31, tailRank_68_31)
  | 3 => (baseRank_68_31, tailRank_68_31)
  | 4 => (baseRank_68_31, tailRank_68_31)
  | 5 => (baseRank_68_31, tailRank_68_31)
  | _ => (baseRank_106_53, tailRank_106_53)
private theorem hpT : ∀ i, decide (i < 6) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => rank_eq_106_53.symm
  | 1, _ => rank_eq_97_46.symm
  | 2, _ => rank_eq_68_31.symm
  | 3, _ => rank_eq_68_31.symm
  | 4, _ => rank_eq_68_31.symm
  | 5, _ => rank_eq_68_31.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (761076, 138568563, 52241517, 29733672699)
  | 1 => (604890, 103389754, 37968668, 20882797104)
  | 2 => (179968, 19221616, 7851040, 2399870544)
  | 3 => (179968, 19221616, 7851040, 2399870544)
  | 4 => (179968, 19221616, 7851040, 2399870544)
  | 5 => (179968, 19221616, 7851040, 2399870544)
  | _ => (761076, 138568563, 52241517, 29733672699)
private theorem hpS : ∀ i, decide (i < 6) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 3) (b.u - 1)
  | 0, _ => groupStats_313_106_53.symm
  | 1, _ => groupStats_295_97_46.symm
  | 2, _ => groupStats_181_68_31.symm
  | 3, _ => groupStats_181_68_31.symm
  | 4, _ => groupStats_181_68_31.symm
  | 5, _ => groupStats_181_68_31.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 6 book 391 2600 6000000 (323, 109, 54, 4200000) 10 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 6)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 3 1 :=
  ⟨6, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨305, 109, 50, 4200000, 16046⟩
  | 1 => ⟨259, 101, 48, 3200000, 23872⟩
  | 2 => ⟨191, 71, 32, 3200000, 53421⟩
  | 3 => ⟨191, 71, 32, 3200000, 2262⟩
  | _ => ⟨305, 109, 50, 4200000, 16046⟩
private def bonds : List AQInterval := [⟨0, 305, 10, 1441778, 1639134, 0, 0, 0⟩, ⟨1, 267, 8, 1639135, 1933201, 10304233758, 9125356947, 0⟩, ⟨2, 182, 4, 1933202, 2373166, 94626647812, 94395689489, 0⟩, ⟨3, 146, 1, 2373167, 6000000, 182124330697, 182019723611, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_50, tailRank_109_50)
  | 1 => (baseRank_101_48, tailRank_101_48)
  | 2 => (baseRank_71_32, tailRank_71_32)
  | 3 => (baseRank_71_32, tailRank_71_32)
  | _ => (baseRank_109_50, tailRank_109_50)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_50.symm
  | 1, _ => rank_eq_101_48.symm
  | 2, _ => rank_eq_71_32.symm
  | 3, _ => rank_eq_71_32.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (769590, 137543430, 54043510, 28836601560)
  | 1 => (554337, 85197672, 36019949, 15243875010)
  | 2 => (206580, 23247400, 9406804, 3060776620)
  | 3 => (206580, 23247400, 9406804, 3060776620)
  | _ => (769590, 137543430, 54043510, 28836601560)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_305_109_50.symm
  | 1, _ => groupStats_259_101_48.symm
  | 2, _ => groupStats_191_71_32.symm
  | 3, _ => groupStats_191_71_32.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_106_49, tailRank_106_49)
  | 1 => (baseRank_98_47, tailRank_98_47)
  | 2 => (baseRank_68_31, tailRank_68_31)
  | 3 => (baseRank_68_31, tailRank_68_31)
  | _ => (baseRank_106_49, tailRank_106_49)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => rank_eq_106_49.symm
  | 1, _ => rank_eq_98_47.symm
  | 2, _ => rank_eq_68_31.symm
  | 3, _ => rank_eq_68_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (701800, 121053975, 47933200, 24476344375)
  | 1 => (499200, 73610576, 31465952, 12621941072)
  | 2 => (178752, 19001520, 7796304, 2360033168)
  | 3 => (178752, 19001520, 7796304, 2360033168)
  | _ => (701800, 121053975, 47933200, 24476344375)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 3) (b.u - 1)
  | 0, _ => groupStats_294_106_49.symm
  | 1, _ => groupStats_248_98_47.symm
  | 2, _ => groupStats_180_68_31.symm
  | 3, _ => groupStats_180_68_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 391 2600 6000000 (323, 109, 54, 4200000) 11 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 3 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p11

end R3

end Koala7000.Anchor25QCert.TailLow7040

end BundlePiece1
