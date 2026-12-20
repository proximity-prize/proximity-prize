import ProximityPrize.SubmissionLower.AnchorCover7024
import ProximityPrize.SubmissionLower.W23ScopedD11H17045CacheBundle000

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.W23ScopedD11H17045

private def book : Nat → BankSpec
  | 0 => ⟨505, 156, 78, 2350000, 661⟩
  | 1 => ⟨530, 166, 79, 3500000, 696⟩
  | 2 => ⟨505, 156, 78, 2350000, 1718⟩
  | 3 => ⟨191, 66, 30, 2350000, 1432⟩
  | 4 => ⟨191, 66, 30, 2350000, 2257⟩
  | 5 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨505, 156, 78, 2350000, 661⟩
private def bonds : List AQInterval := [⟨0, 476, 13, 1438338, 1451767, 1205688415, 0, 3⟩, ⟨1, 503, 14, 1451768, 1456268, 0, 0, 0⟩, ⟨1, 504, 14, 1456269, 1542155, 4222695260, 0, 0⟩, ⟨2, 476, 13, 1542156, 1801566, 1205688415, 0, 0⟩, ⟨3, 176, 4, 1801567, 2251567, 20623134577, 20391251266, 0⟩, ⟨3, 176, 4, 2251568, 2701568, 0, 0, 0⟩, ⟨3, 176, 4, 2701569, 2953089, 0, 0, 0⟩, ⟨3, 176, 4, 2953090, 2957590, 0, 0, 0⟩, ⟨4, 176, 4, 2957591, 3330092, 0, 0, 0⟩, ⟨4, 176, 4, 3330093, 3780093, 0, 0, 0⟩, ⟨5, 269, 3, 3780094, 4230094, 0, 0, 0⟩, ⟨5, 269, 3, 4230095, 4680095, 0, 0, 0⟩, ⟨5, 269, 3, 4680096, 5130096, 0, 0, 0⟩, ⟨5, 269, 3, 5130097, 5580097, 0, 0, 0⟩, ⟨5, 269, 3, 5580098, 6030098, 0, 0, 0⟩, ⟨5, 269, 3, 6030099, 6480099, 0, 0, 0⟩, ⟨5, 269, 3, 6480100, 6930100, 0, 0, 0⟩, ⟨5, 269, 3, 6930101, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.W23ScopedD11H17045Cache.baseRank_156_78, Koala7000.Anchor25QCert.W23ScopedD11H17045Cache.tailRank_156_78)
  | 1 => (Koala7000.Anchor25QCert.W23ScopedD11H17045Cache.baseRank_166_79, Koala7000.Anchor25QCert.W23ScopedD11H17045Cache.tailRank_166_79)
  | 2 => (Koala7000.Anchor25QCert.W23ScopedD11H17045Cache.baseRank_156_78, Koala7000.Anchor25QCert.W23ScopedD11H17045Cache.tailRank_156_78)
  | 3 => (Koala7000.Anchor25QCert.W23ScopedD11H17045Cache.baseRank_66_30, Koala7000.Anchor25QCert.W23ScopedD11H17045Cache.tailRank_66_30)
  | 4 => (Koala7000.Anchor25QCert.W23ScopedD11H17045Cache.baseRank_66_30, Koala7000.Anchor25QCert.W23ScopedD11H17045Cache.tailRank_66_30)
  | 5 => (Koala7000.Anchor25QCert.W23ScopedD11H17045Cache.baseRank_88_43, Koala7000.Anchor25QCert.W23ScopedD11H17045Cache.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.W23ScopedD11H17045Cache.baseRank_156_78, Koala7000.Anchor25QCert.W23ScopedD11H17045Cache.tailRank_156_78)
private theorem hyT : ∀ i, i < 6 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.W23ScopedD11H17045Cache.rank_eq_156_78.symm
  | 1, _ => Koala7000.Anchor25QCert.W23ScopedD11H17045Cache.rank_eq_166_79.symm
  | 2, _ => Koala7000.Anchor25QCert.W23ScopedD11H17045Cache.rank_eq_156_78.symm
  | 3, _ => Koala7000.Anchor25QCert.W23ScopedD11H17045Cache.rank_eq_66_30.symm
  | 4, _ => Koala7000.Anchor25QCert.W23ScopedD11H17045Cache.rank_eq_66_30.symm
  | 5, _ => Koala7000.Anchor25QCert.W23ScopedD11H17045Cache.rank_eq_88_43.symm
  | k + 6, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (2671148, 775394322, 270869196, 267246173050)
  | 1 => (3153920, 962528160, 339835200, 348351968800)
  | 2 => (2671148, 775394322, 270869196, 267246173050)
  | 3 => (182373, 20314517, 7742746, 2664654197)
  | 4 => (182373, 20314517, 7742746, 2664654197)
  | 5 => (487784, 79655026, 27846962, 15450598174)
  | _ => (2671148, 775394322, 270869196, 267246173050)
private theorem hyS : ∀ i, i < 6 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.W23ScopedD11H17045Cache.groupStats_505_156_78.symm
  | 1, _ => Koala7000.Anchor25QCert.W23ScopedD11H17045Cache.groupStats_530_166_79.symm
  | 2, _ => Koala7000.Anchor25QCert.W23ScopedD11H17045Cache.groupStats_505_156_78.symm
  | 3, _ => Koala7000.Anchor25QCert.W23ScopedD11H17045Cache.groupStats_191_66_30.symm
  | 4, _ => Koala7000.Anchor25QCert.W23ScopedD11H17045Cache.groupStats_191_66_30.symm
  | 5, _ => Koala7000.Anchor25QCert.W23ScopedD11H17045Cache.groupStats_284_88_43.symm
  | k + 6, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.W23ScopedD11H17045Cache.baseRank_152_77, Koala7000.Anchor25QCert.W23ScopedD11H17045Cache.tailRank_152_77)
  | 1 => (Koala7000.Anchor25QCert.W23ScopedD11H17045Cache.baseRank_162_78, Koala7000.Anchor25QCert.W23ScopedD11H17045Cache.tailRank_162_78)
  | 2 => (Koala7000.Anchor25QCert.W23ScopedD11H17045Cache.baseRank_152_77, Koala7000.Anchor25QCert.W23ScopedD11H17045Cache.tailRank_152_77)
  | 3 => (Koala7000.Anchor25QCert.W23ScopedD11H17045Cache.baseRank_62_29, Koala7000.Anchor25QCert.W23ScopedD11H17045Cache.tailRank_62_29)
  | 4 => (Koala7000.Anchor25QCert.W23ScopedD11H17045Cache.baseRank_62_29, Koala7000.Anchor25QCert.W23ScopedD11H17045Cache.tailRank_62_29)
  | 5 => (Koala7000.Anchor25QCert.W23ScopedD11H17045Cache.baseRank_84_42, Koala7000.Anchor25QCert.W23ScopedD11H17045Cache.tailRank_84_42)
  | _ => (Koala7000.Anchor25QCert.W23ScopedD11H17045Cache.baseRank_152_77, Koala7000.Anchor25QCert.W23ScopedD11H17045Cache.tailRank_152_77)
private theorem hpT : ∀ i, decide (i < 6) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.W23ScopedD11H17045Cache.rank_eq_152_77.symm
  | 1, _ => Koala7000.Anchor25QCert.W23ScopedD11H17045Cache.rank_eq_162_78.symm
  | 2, _ => Koala7000.Anchor25QCert.W23ScopedD11H17045Cache.rank_eq_152_77.symm
  | 3, _ => Koala7000.Anchor25QCert.W23ScopedD11H17045Cache.rank_eq_62_29.symm
  | 4, _ => Koala7000.Anchor25QCert.W23ScopedD11H17045Cache.rank_eq_62_29.symm
  | 5, _ => Koala7000.Anchor25QCert.W23ScopedD11H17045Cache.rank_eq_84_42.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (2484251, 705082609, 245470918, 237685611779)
  | 1 => (2947885, 880598385, 310143730, 312046177585)
  | 2 => (2484251, 705082609, 245470918, 237685611779)
  | 3 => (153000, 16054205, 6112660, 1984465505)
  | 4 => (153000, 16054205, 6112660, 1984465505)
  | 5 => (428968, 67277714, 23382884, 12541482254)
  | _ => (2484251, 705082609, 245470918, 237685611779)
private theorem hpS : ∀ i, decide (i < 6) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.W23ScopedD11H17045Cache.groupStats_494_152_77.symm
  | 1, _ => Koala7000.Anchor25QCert.W23ScopedD11H17045Cache.groupStats_519_162_78.symm
  | 2, _ => Koala7000.Anchor25QCert.W23ScopedD11H17045Cache.groupStats_494_152_77.symm
  | 3, _ => Koala7000.Anchor25QCert.W23ScopedD11H17045Cache.groupStats_180_62_29.symm
  | 4, _ => Koala7000.Anchor25QCert.W23ScopedD11H17045Cache.groupStats_180_62_29.symm
  | 5, _ => Koala7000.Anchor25QCert.W23ScopedD11H17045Cache.groupStats_273_84_42.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 6 book 3350 3439 6950000 (530, 166, 79, 3500000) 11 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 6)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)

theorem witness {a lam : ℕ}
    (ha1 : 1 ≤ a) (ha2 : a ≤ aMax7014)
    (hlam : lamStartExact 11 4 3350 3439 ≤ lam) (hlim : lam ≤ 6950000) :
    CertWitness 3350 3439 6950000 (530, 166, 79, 3500000) 11 4 1 a lam :=
  covers_book (book := book) (by decide +kernel) tested ha1 ha2 hlam hlim

#print axioms witness

theorem quote {m : ℕ} (hlo : 3350 ≤ m) (hhi : m ≤ 3439) :
    Quote true m 11 4 1 (530, 166, 79, 3500000) :=
  quote_book (book := book) (by decide +kernel) hlo hhi (by decide) tested

#print axioms quote

end Koala7000.Anchor25QCert.W23ScopedD11H17045
