import ProximityPrize.SubmissionLower.AnchorCover7024
import ProximityPrize.SubmissionLower.W23ScopedD12H17045CacheBundle000

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.W23ScopedD12H17045

private def book : Nat → BankSpec
  | 0 => ⟨560, 178, 88, 2350000, 738⟩
  | 1 => ⟨560, 179, 88, 6000000, 957⟩
  | 2 => ⟨516, 166, 79, 3000000, 958⟩
  | 3 => ⟨505, 160, 78, 2350000, 1665⟩
  | 4 => ⟨191, 66, 30, 2350000, 2257⟩
  | 5 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨560, 178, 88, 2350000, 738⟩
private def bonds : List AQInterval := [⟨0, 535, 14, 1569409, 1635787, 343065294837, 316823501034, 0⟩, ⟨1, 531, 14, 1635788, 1670272, 0, 0, 0⟩, ⟨2, 490, 13, 1670273, 1689723, 8143013039, 0, 0⟩, ⟨3, 484, 13, 1689724, 1864030, 0, 0, 0⟩, ⟨4, 176, 4, 1864031, 3328977, 20510334577, 20278474738, 0⟩, ⟨5, 271, 3, 3328978, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.W23ScopedD12H17045Cache.baseRank_178_88, Koala7000.Anchor25QCert.W23ScopedD12H17045Cache.tailRank_178_88)
  | 1 => (Koala7000.Anchor25QCert.W23ScopedD12H17045Cache.baseRank_179_88, Koala7000.Anchor25QCert.W23ScopedD12H17045Cache.tailRank_179_88)
  | 2 => (Koala7000.Anchor25QCert.W23ScopedD12H17045Cache.baseRank_166_79, Koala7000.Anchor25QCert.W23ScopedD12H17045Cache.tailRank_166_79)
  | 3 => (Koala7000.Anchor25QCert.W23ScopedD12H17045Cache.baseRank_160_78, Koala7000.Anchor25QCert.W23ScopedD12H17045Cache.tailRank_160_78)
  | 4 => (Koala7000.Anchor25QCert.W23ScopedD12H17045Cache.baseRank_66_30, Koala7000.Anchor25QCert.W23ScopedD12H17045Cache.tailRank_66_30)
  | 5 => (Koala7000.Anchor25QCert.W23ScopedD12H17045Cache.baseRank_88_43, Koala7000.Anchor25QCert.W23ScopedD12H17045Cache.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.W23ScopedD12H17045Cache.baseRank_178_88, Koala7000.Anchor25QCert.W23ScopedD12H17045Cache.tailRank_178_88)
private theorem hyT : ∀ i, i < 6 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.W23ScopedD12H17045Cache.rank_eq_178_88.symm
  | 1, _ => Koala7000.Anchor25QCert.W23ScopedD12H17045Cache.rank_eq_179_88.symm
  | 2, _ => Koala7000.Anchor25QCert.W23ScopedD12H17045Cache.rank_eq_166_79.symm
  | 3, _ => Koala7000.Anchor25QCert.W23ScopedD12H17045Cache.rank_eq_160_78.symm
  | 4, _ => Koala7000.Anchor25QCert.W23ScopedD12H17045Cache.rank_eq_66_30.symm
  | 5, _ => Koala7000.Anchor25QCert.W23ScopedD12H17045Cache.rank_eq_88_43.symm
  | k + 6, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (3822728, 1235008411, 442038614, 472536487059)
  | 1 => (3860642, 1248154156, 448825220, 477680309254)
  | 2 => (3055360, 910932000, 328956080, 321339777440)
  | 3 => (2793282, 813448306, 290227040, 280655022064)
  | 4 => (182373, 20314517, 7742746, 2664654197)
  | 5 => (487784, 79655026, 27846962, 15450598174)
  | _ => (3822728, 1235008411, 442038614, 472536487059)
private theorem hyS : ∀ i, i < 6 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.W23ScopedD12H17045Cache.groupStats_560_178_88.symm
  | 1, _ => Koala7000.Anchor25QCert.W23ScopedD12H17045Cache.groupStats_560_179_88.symm
  | 2, _ => Koala7000.Anchor25QCert.W23ScopedD12H17045Cache.groupStats_516_166_79.symm
  | 3, _ => Koala7000.Anchor25QCert.W23ScopedD12H17045Cache.groupStats_505_160_78.symm
  | 4, _ => Koala7000.Anchor25QCert.W23ScopedD12H17045Cache.groupStats_191_66_30.symm
  | 5, _ => Koala7000.Anchor25QCert.W23ScopedD12H17045Cache.groupStats_284_88_43.symm
  | k + 6, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.W23ScopedD12H17045Cache.baseRank_174_87, Koala7000.Anchor25QCert.W23ScopedD12H17045Cache.tailRank_174_87)
  | 1 => (Koala7000.Anchor25QCert.W23ScopedD12H17045Cache.baseRank_175_87, Koala7000.Anchor25QCert.W23ScopedD12H17045Cache.tailRank_175_87)
  | 2 => (Koala7000.Anchor25QCert.W23ScopedD12H17045Cache.baseRank_162_78, Koala7000.Anchor25QCert.W23ScopedD12H17045Cache.tailRank_162_78)
  | 3 => (Koala7000.Anchor25QCert.W23ScopedD12H17045Cache.baseRank_156_77, Koala7000.Anchor25QCert.W23ScopedD12H17045Cache.tailRank_156_77)
  | 4 => (Koala7000.Anchor25QCert.W23ScopedD12H17045Cache.baseRank_62_29, Koala7000.Anchor25QCert.W23ScopedD12H17045Cache.tailRank_62_29)
  | 5 => (Koala7000.Anchor25QCert.W23ScopedD12H17045Cache.baseRank_84_42, Koala7000.Anchor25QCert.W23ScopedD12H17045Cache.tailRank_84_42)
  | _ => (Koala7000.Anchor25QCert.W23ScopedD12H17045Cache.baseRank_174_87, Koala7000.Anchor25QCert.W23ScopedD12H17045Cache.tailRank_174_87)
private theorem hpT : ∀ i, decide (i < 6) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.W23ScopedD12H17045Cache.rank_eq_174_87.symm
  | 1, _ => Koala7000.Anchor25QCert.W23ScopedD12H17045Cache.rank_eq_175_87.symm
  | 2, _ => Koala7000.Anchor25QCert.W23ScopedD12H17045Cache.rank_eq_162_78.symm
  | 3, _ => Koala7000.Anchor25QCert.W23ScopedD12H17045Cache.rank_eq_156_77.symm
  | 4, _ => Koala7000.Anchor25QCert.W23ScopedD12H17045Cache.rank_eq_62_29.symm
  | 5, _ => Koala7000.Anchor25QCert.W23ScopedD12H17045Cache.rank_eq_84_42.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (3577728, 1130931824, 404433304, 423429643824)
  | 1 => (3614468, 1143385848, 410862804, 428196770452)
  | 2 => (2847160, 829027185, 299289130, 285639842985)
  | 3 => (2595840, 737867000, 263027856, 248519800360)
  | 4 => (151980, 15870605, 6070745, 1951417505)
  | 5 => (427119, 66772937, 23279641, 12403678133)
  | _ => (3577728, 1130931824, 404433304, 423429643824)
private theorem hpS : ∀ i, decide (i < 6) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.W23ScopedD12H17045Cache.groupStats_548_174_87.symm
  | 1, _ => Koala7000.Anchor25QCert.W23ScopedD12H17045Cache.groupStats_548_175_87.symm
  | 2, _ => Koala7000.Anchor25QCert.W23ScopedD12H17045Cache.groupStats_504_162_78.symm
  | 3, _ => Koala7000.Anchor25QCert.W23ScopedD12H17045Cache.groupStats_493_156_77.symm
  | 4, _ => Koala7000.Anchor25QCert.W23ScopedD12H17045Cache.groupStats_179_62_29.symm
  | 5, _ => Koala7000.Anchor25QCert.W23ScopedD12H17045Cache.groupStats_272_84_42.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 6 book 3350 3439 6950000 (560, 179, 88, 6000000) 12 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 6)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)

theorem witness {a lam : ℕ}
    (ha1 : 1 ≤ a) (ha2 : a ≤ aMax7014)
    (hlam : lamStartExact 12 4 3350 3439 ≤ lam) (hlim : lam ≤ 6950000) :
    CertWitness 3350 3439 6950000 (560, 179, 88, 6000000) 12 4 1 a lam :=
  covers_book (book := book) (by decide +kernel) tested ha1 ha2 hlam hlim

#print axioms witness

theorem quote {m : ℕ} (hlo : 3350 ≤ m) (hhi : m ≤ 3439) :
    Quote true m 12 4 1 (560, 179, 88, 6000000) :=
  quote_book (book := book) (by decide +kernel) hlo hhi (by decide) tested

#print axioms quote

end Koala7000.Anchor25QCert.W23ScopedD12H17045
