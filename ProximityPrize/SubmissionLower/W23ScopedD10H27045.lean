import ProximityPrize.SubmissionLower.AnchorCover7024
import ProximityPrize.SubmissionLower.W23ScopedD10H27045CacheBundle000

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.W23ScopedD10H27045

private def book : Nat → BankSpec
  | 0 => ⟨505, 161, 80, 2350000, 1911⟩
  | 1 => ⟨191, 60, 27, 2350000, 1402⟩
  | 2 => ⟨191, 60, 27, 2350000, 2251⟩
  | 3 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨505, 161, 80, 2350000, 1911⟩
private def bonds : List AQInterval := [⟨0, 472, 14, 1307267, 1632235, 0, 0, 0⟩, ⟨1, 172, 4, 1632236, 2712290, 13169002085, 12924211715, 0⟩, ⟨2, 172, 4, 2712291, 3070207, 9905119618, 9613549834, 0⟩, ⟨3, 268, 3, 3070208, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.W23ScopedD10H27045Cache.baseRank_161_80, Koala7000.Anchor25QCert.W23ScopedD10H27045Cache.tailRank_161_80)
  | 1 => (Koala7000.Anchor25QCert.W23ScopedD10H27045Cache.baseRank_60_27, Koala7000.Anchor25QCert.W23ScopedD10H27045Cache.tailRank_60_27)
  | 2 => (Koala7000.Anchor25QCert.W23ScopedD10H27045Cache.baseRank_60_27, Koala7000.Anchor25QCert.W23ScopedD10H27045Cache.tailRank_60_27)
  | 3 => (Koala7000.Anchor25QCert.W23ScopedD10H27045Cache.baseRank_88_43, Koala7000.Anchor25QCert.W23ScopedD10H27045Cache.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.W23ScopedD10H27045Cache.baseRank_161_80, Koala7000.Anchor25QCert.W23ScopedD10H27045Cache.tailRank_161_80)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.W23ScopedD10H27045Cache.rank_eq_161_80.symm
  | 1, _ => Koala7000.Anchor25QCert.W23ScopedD10H27045Cache.rank_eq_60_27.symm
  | 2, _ => Koala7000.Anchor25QCert.W23ScopedD10H27045Cache.rank_eq_60_27.symm
  | 3, _ => Koala7000.Anchor25QCert.W23ScopedD10H27045Cache.rank_eq_88_43.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (2826171, 823685490, 295519185, 284261603850)
  | 1 => (154224, 16964878, 5963048, 2215853066)
  | 2 => (154224, 16964878, 5963048, 2215853066)
  | 3 => (487784, 79655026, 27846962, 15450598174)
  | _ => (2826171, 823685490, 295519185, 284261603850)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.W23ScopedD10H27045Cache.groupStats_505_161_80.symm
  | 1, _ => Koala7000.Anchor25QCert.W23ScopedD10H27045Cache.groupStats_191_60_27.symm
  | 2, _ => Koala7000.Anchor25QCert.W23ScopedD10H27045Cache.groupStats_191_60_27.symm
  | 3, _ => Koala7000.Anchor25QCert.W23ScopedD10H27045Cache.groupStats_284_88_43.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.W23ScopedD10H27045Cache.baseRank_157_78, Koala7000.Anchor25QCert.W23ScopedD10H27045Cache.tailRank_157_78)
  | 1 => (Koala7000.Anchor25QCert.W23ScopedD10H27045Cache.baseRank_56_25, Koala7000.Anchor25QCert.W23ScopedD10H27045Cache.tailRank_56_25)
  | 2 => (Koala7000.Anchor25QCert.W23ScopedD10H27045Cache.baseRank_56_25, Koala7000.Anchor25QCert.W23ScopedD10H27045Cache.tailRank_56_25)
  | 3 => (Koala7000.Anchor25QCert.W23ScopedD10H27045Cache.baseRank_84_41, Koala7000.Anchor25QCert.W23ScopedD10H27045Cache.tailRank_84_41)
  | _ => (Koala7000.Anchor25QCert.W23ScopedD10H27045Cache.baseRank_157_78, Koala7000.Anchor25QCert.W23ScopedD10H27045Cache.tailRank_157_78)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.W23ScopedD10H27045Cache.rank_eq_157_78.symm
  | 1, _ => Koala7000.Anchor25QCert.W23ScopedD10H27045Cache.rank_eq_56_25.symm
  | 2, _ => Koala7000.Anchor25QCert.W23ScopedD10H27045Cache.rank_eq_56_25.symm
  | 3, _ => Koala7000.Anchor25QCert.W23ScopedD10H27045Cache.rank_eq_84_41.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (2638600, 753290280, 269077160, 254767978480)
  | 1 => (128128, 13330512, 4621006, 1649165232)
  | 2 => (128128, 13330512, 4621006, 1649165232)
  | 3 => (430584, 67747526, 23466555, 12673427074)
  | _ => (2638600, 753290280, 269077160, 254767978480)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.W23ScopedD10H27045Cache.groupStats_495_157_78.symm
  | 1, _ => Koala7000.Anchor25QCert.W23ScopedD10H27045Cache.groupStats_181_56_25.symm
  | 2, _ => Koala7000.Anchor25QCert.W23ScopedD10H27045Cache.groupStats_181_56_25.symm
  | 3, _ => Koala7000.Anchor25QCert.W23ScopedD10H27045Cache.groupStats_274_84_41.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 3350 3439 6950000 (505, 163, 81, 2350000) 10 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)

theorem witness {a lam : ℕ}
    (ha1 : 1 ≤ a) (ha2 : a ≤ aMax7014)
    (hlam : lamStartExact 10 4 3350 3439 ≤ lam) (hlim : lam ≤ 6950000) :
    CertWitness 3350 3439 6950000 (505, 163, 81, 2350000) 10 4 2 a lam :=
  covers_book (book := book) (by decide +kernel) tested ha1 ha2 hlam hlim

#print axioms witness

theorem quote {m : ℕ} (hlo : 3350 ≤ m) (hhi : m ≤ 3439) :
    Quote true m 10 4 2 (505, 163, 81, 2350000) :=
  quote_book (book := book) (by decide +kernel) hlo hhi (by decide) tested

#print axioms quote

end Koala7000.Anchor25QCert.W23ScopedD10H27045
