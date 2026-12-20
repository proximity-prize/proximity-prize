import ProximityPrize.SubmissionLower.Rated7039
import ProximityPrize.SubmissionLower.RouteStats7044AG13
import ProximityPrize.SubmissionLower.RouteStats7044AG14
import ProximityPrize.SubmissionLower.RouteStats7044AG5
import ProximityPrize.SubmissionLower.RouteStats7044AG6
import ProximityPrize.SubmissionLower.RouteStats7044AG8

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 62000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

namespace block3200_11_4_1
def book : Nat → BankSpec
  | 0 => ⟨466, 144, 72, 2350000, 1710⟩
  | 1 => ⟨191, 66, 30, 2350000, 2257⟩
  | 2 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨466, 144, 72, 2350000, 1710⟩
theorem valid : ∀ i : Fin 3, (book i).D ≤ (book i).A := by decide +kernel
def bonds : List AQInterval := [⟨0, 442, 12, 1438577, 1801566, 0, 0, 0⟩, ⟨1, 176, 4, 1801567, 3330092, 14001438546, 13578268883, 0⟩, ⟨2, 269, 3, 3330093, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_144_72,tailRank_144_72)
  | 1 => (baseRank_66_30,tailRank_66_30)
  | 2 => (baseRank_88_43,tailRank_88_43)
  | _ => (baseRank_144_72,tailRank_144_72)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_144_72.symm
  | 1, _ => rank_eq_66_30.symm
  | 2, _ => rank_eq_88_43.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (2104955, 563866819, 196997508, 179346924797)
  | 1 => (182373, 20314517, 7742746, 2664654197)
  | 2 => (487784, 79655026, 27846962, 15450598174)
  | _ => (2104955, 563866819, 196997508, 179346924797)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => scalarA_466_144_72.symm
  | 1, _ => scalarA_191_66_30.symm
  | 2, _ => scalarA_284_88_43.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_140_71,tailRank_140_71)
  | 1 => (baseRank_62_29,tailRank_62_29)
  | 2 => (baseRank_84_42,tailRank_84_42)
  | _ => (baseRank_140_71,tailRank_140_71)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => rank_eq_140_71.symm
  | 1, _ => rank_eq_62_29.symm
  | 2, _ => rank_eq_84_42.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1945826, 508662105, 177056250, 157945141305)
  | 1 => (153000, 16054205, 6112660, 1984465505)
  | 2 => (428968, 67277714, 23382884, 12541482254)
  | _ => (1945826, 508662105, 177056250, 157945141305)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 4) (b.u - 1)
  | 0, _ => scalarA_455_140_71.symm
  | 1, _ => scalarA_180_62_29.symm
  | 2, _ => scalarA_273_84_42.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
theorem tested : Rated.checkProfileCanon 3 book 2601 3200 hMaxHi (466, 148, 74, 2350000) 11 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)

end block3200_11_4_1

namespace block3200_12_4_1
def book : Nat → BankSpec
  | 0 => ⟨461, 148, 72, 2350000, 1709⟩
  | 1 => ⟨191, 66, 30, 2350000, 2257⟩
  | 2 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨461, 148, 72, 2350000, 1709⟩
theorem valid : ∀ i : Fin 3, (book i).D ≤ (book i).A := by decide +kernel
def bonds : List AQInterval := [⟨0, 446, 12, 1569648, 1864030, 24080139498, 9474638262, 0⟩, ⟨1, 176, 4, 1864031, 3328977, 4644953236, 4185971185, 0⟩, ⟨2, 271, 3, 3328978, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_148_72,tailRank_148_72)
  | 1 => (baseRank_66_30,tailRank_66_30)
  | 2 => (baseRank_88_43,tailRank_88_43)
  | _ => (baseRank_148_72,tailRank_148_72)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_148_72.symm
  | 1, _ => rank_eq_66_30.symm
  | 2, _ => rank_eq_88_43.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (2180948, 580767341, 209480070, 183033469619)
  | 1 => (182373, 20314517, 7742746, 2664654197)
  | 2 => (487784, 79655026, 27846962, 15450598174)
  | _ => (2180948, 580767341, 209480070, 183033469619)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => scalarA_461_148_72.symm
  | 1, _ => scalarA_191_66_30.symm
  | 2, _ => scalarA_284_88_43.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_144_71,tailRank_144_71)
  | 1 => (baseRank_62_29,tailRank_62_29)
  | 2 => (baseRank_84_42,tailRank_84_42)
  | _ => (baseRank_144_71,tailRank_144_71)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => rank_eq_144_71.symm
  | 1, _ => rank_eq_62_29.symm
  | 2, _ => rank_eq_84_42.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (2013984, 522276756, 188261040, 160311448524)
  | 1 => (151980, 15870605, 6070745, 1951417505)
  | 2 => (427119, 66772937, 23279641, 12403678133)
  | _ => (2013984, 522276756, 188261040, 160311448524)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 4) (b.u - 1)
  | 0, _ => scalarA_449_144_71.symm
  | 1, _ => scalarA_179_62_29.symm
  | 2, _ => scalarA_272_84_42.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
theorem tested : Rated.checkProfileCanon 3 book 2601 3200 hMaxHi (466, 148, 74, 2350000) 12 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)

end block3200_12_4_1

namespace block3200_10_4_2
def book : Nat → BankSpec
  | 0 => ⟨456, 142, 67, 2350000, 1698⟩
  | 1 => ⟨191, 60, 27, 2350000, 2251⟩
  | 2 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨456, 142, 67, 2350000, 1698⟩
theorem valid : ∀ i : Fin 3, (book i).D ≤ (book i).A := by decide +kernel
def bonds : List AQInterval := [⟨0, 424, 12, 1307506, 1632235, 94189313301, 82071660565, 0⟩, ⟨1, 172, 4, 1632236, 3070207, 9905119618, 9613549834, 0⟩, ⟨2, 268, 3, 3070208, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_142_67,tailRank_142_67)
  | 1 => (baseRank_60_27,tailRank_60_27)
  | 2 => (baseRank_88_43,tailRank_88_43)
  | _ => (baseRank_142_67,tailRank_142_67)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_142_67.symm
  | 1, _ => rank_eq_60_27.symm
  | 2, _ => rank_eq_88_43.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1994848, 523403412, 183759460, 162959612452)
  | 1 => (154224, 16964878, 5963048, 2215853066)
  | 2 => (487784, 79655026, 27846962, 15450598174)
  | _ => (1994848, 523403412, 183759460, 162959612452)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => scalarA_456_142_67.symm
  | 1, _ => scalarA_191_60_27.symm
  | 2, _ => scalarA_284_88_43.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_138_65,tailRank_138_65)
  | 1 => (baseRank_56_25,tailRank_56_25)
  | 2 => (baseRank_84_41,tailRank_84_41)
  | _ => (baseRank_138_65,tailRank_138_65)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => rank_eq_138_65.symm
  | 1, _ => rank_eq_56_25.symm
  | 2, _ => rank_eq_84_41.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1846152, 473383735, 165275528, 144119338583)
  | 1 => (128128, 13330512, 4621006, 1649165232)
  | 2 => (430584, 67747526, 23466555, 12673427074)
  | _ => (1846152, 473383735, 165275528, 144119338583)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 4) (b.u - 2)
  | 0, _ => scalarA_446_138_65.symm
  | 1, _ => scalarA_181_56_25.symm
  | 2, _ => scalarA_274_84_41.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
theorem tested : Rated.checkProfileCanon 3 book 2601 3200 hMaxHi (466, 148, 74, 2350000) 10 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)

end block3200_10_4_2

namespace block3200_11_4_2
def book : Nat → BankSpec
  | 0 => ⟨466, 144, 72, 2350000, 1710⟩
  | 1 => ⟨191, 66, 30, 2350000, 2257⟩
  | 2 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨466, 144, 72, 2350000, 1710⟩
theorem valid : ∀ i : Fin 3, (book i).D ≤ (book i).A := by decide +kernel
def bonds : List AQInterval := [⟨0, 442, 12, 1438577, 1801566, 0, 0, 0⟩, ⟨1, 177, 4, 1801567, 3342338, 10649375978, 10327865276, 0⟩, ⟨2, 269, 3, 3342339, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_144_72,tailRank_144_72)
  | 1 => (baseRank_66_30,tailRank_66_30)
  | 2 => (baseRank_88_43,tailRank_88_43)
  | _ => (baseRank_144_72,tailRank_144_72)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_144_72.symm
  | 1, _ => rank_eq_66_30.symm
  | 2, _ => rank_eq_88_43.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (2104955, 563866819, 196997508, 179346924797)
  | 1 => (182373, 20314517, 7742746, 2664654197)
  | 2 => (487784, 79655026, 27846962, 15450598174)
  | _ => (2104955, 563866819, 196997508, 179346924797)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => scalarA_466_144_72.symm
  | 1, _ => scalarA_191_66_30.symm
  | 2, _ => scalarA_284_88_43.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_140_70,tailRank_140_70)
  | 1 => (baseRank_62_28,tailRank_62_28)
  | 2 => (baseRank_84_41,tailRank_84_41)
  | _ => (baseRank_140_70,tailRank_140_70)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => rank_eq_140_70.symm
  | 1, _ => rank_eq_62_28.symm
  | 2, _ => rank_eq_84_41.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1945826, 508662105, 177056250, 157945141305)
  | 1 => (152250, 15975085, 6067670, 1974711935)
  | 2 => (428736, 67241174, 23363396, 12534686626)
  | _ => (1945826, 508662105, 177056250, 157945141305)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 4) (b.u - 2)
  | 0, _ => scalarA_455_140_70.symm
  | 1, _ => scalarA_180_62_28.symm
  | 2, _ => scalarA_273_84_41.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
theorem tested : Rated.checkProfileCanon 3 book 2601 3200 hMaxHi (466, 148, 74, 2350000) 11 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)

end block3200_11_4_2

namespace block3200_12_4_2
def book : Nat → BankSpec
  | 0 => ⟨466, 148, 74, 2350000, 1714⟩
  | 1 => ⟨191, 66, 30, 2350000, 2257⟩
  | 2 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨466, 148, 74, 2350000, 1714⟩
theorem valid : ∀ i : Fin 3, (book i).D ≤ (book i).A := by decide +kernel
def bonds : List AQInterval := [⟨0, 449, 12, 1569648, 1855812, 9635514273, 0, 0⟩, ⟨1, 177, 4, 1855813, 3319660, 4881305258, 4578917196, 0⟩, ⟨2, 271, 3, 3319661, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_148_74,tailRank_148_74)
  | 1 => (baseRank_66_30,tailRank_66_30)
  | 2 => (baseRank_88_43,tailRank_88_43)
  | _ => (baseRank_148_74,tailRank_148_74)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_148_74.symm
  | 1, _ => rank_eq_66_30.symm
  | 2, _ => rank_eq_88_43.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (2210625, 594232500, 212478975, 189219251250)
  | 1 => (182373, 20314517, 7742746, 2664654197)
  | 2 => (487784, 79655026, 27846962, 15450598174)
  | _ => (2210625, 594232500, 212478975, 189219251250)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => scalarA_466_148_74.symm
  | 1, _ => scalarA_191_66_30.symm
  | 2, _ => scalarA_284_88_43.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_144_72,tailRank_144_72)
  | 1 => (baseRank_62_28,tailRank_62_28)
  | 2 => (baseRank_84_41,tailRank_84_41)
  | _ => (baseRank_144_72,tailRank_144_72)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => rank_eq_144_72.symm
  | 1, _ => rank_eq_62_28.symm
  | 2, _ => rank_eq_84_41.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (2041007, 534418765, 190869012, 165785333883)
  | 1 => (151235, 15792385, 6026055, 1941825935)
  | 2 => (426888, 66736670, 23260237, 12396957034)
  | _ => (2041007, 534418765, 190869012, 165785333883)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 4) (b.u - 2)
  | 0, _ => scalarA_454_144_72.symm
  | 1, _ => scalarA_179_62_28.symm
  | 2, _ => scalarA_272_84_41.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
theorem tested : Rated.checkProfileCanon 3 book 2601 3200 hMaxHi (466, 148, 74, 2350000) 12 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)

end block3200_12_4_2

end Koala7000.Anchor25QCert
