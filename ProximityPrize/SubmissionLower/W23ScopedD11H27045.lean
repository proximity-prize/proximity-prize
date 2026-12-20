import ProximityPrize.SubmissionLower.AnchorCover7024
import ProximityPrize.SubmissionLower.W23ScopedD11H27045CacheBundle000

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.W23ScopedD11H27045

private def book : Nat → BankSpec
  | 0 => ⟨505, 156, 77, 2350000, 661⟩
  | 1 => ⟨532, 168, 81, 3500000, 700⟩
  | 2 => ⟨505, 156, 77, 2350000, 1721⟩
  | 3 => ⟨191, 66, 30, 2350000, 1463⟩
  | 4 => ⟨191, 66, 30, 2350000, 2257⟩
  | 5 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨505, 156, 77, 2350000, 661⟩
private def bonds : List AQInterval := [⟨0, 476, 13, 1438338, 1451702, 742742159, 0, 3⟩, ⟨1, 506, 14, 1451703, 1456203, 0, 0, 0⟩, ⟨1, 506, 14, 1456204, 1544042, 0, 0, 0⟩, ⟨2, 476, 13, 1544043, 1801566, 742742159, 0, 0⟩, ⟨3, 176, 4, 1801567, 2251567, 15159384577, 14928638191, 0⟩, ⟨3, 176, 4, 2251568, 2701568, 0, 0, 0⟩, ⟨3, 176, 4, 2701569, 2965366, 0, 0, 0⟩, ⟨3, 176, 4, 2965367, 2969867, 0, 0, 0⟩, ⟨4, 177, 4, 2969868, 3342338, 0, 0, 0⟩, ⟨4, 177, 4, 3342339, 3792339, 0, 0, 0⟩, ⟨5, 269, 3, 3792340, 4242340, 0, 0, 0⟩, ⟨5, 269, 3, 4242341, 4692341, 0, 0, 0⟩, ⟨5, 269, 3, 4692342, 5142342, 0, 0, 0⟩, ⟨5, 269, 3, 5142343, 5592343, 0, 0, 0⟩, ⟨5, 269, 3, 5592344, 6042344, 0, 0, 0⟩, ⟨5, 269, 3, 6042345, 6492345, 0, 0, 0⟩, ⟨5, 269, 3, 6492346, 6942346, 0, 0, 0⟩, ⟨5, 269, 3, 6942347, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.W23ScopedD11H27045Cache.baseRank_156_77, Koala7000.Anchor25QCert.W23ScopedD11H27045Cache.tailRank_156_77)
  | 1 => (Koala7000.Anchor25QCert.W23ScopedD11H27045Cache.baseRank_168_81, Koala7000.Anchor25QCert.W23ScopedD11H27045Cache.tailRank_168_81)
  | 2 => (Koala7000.Anchor25QCert.W23ScopedD11H27045Cache.baseRank_156_77, Koala7000.Anchor25QCert.W23ScopedD11H27045Cache.tailRank_156_77)
  | 3 => (Koala7000.Anchor25QCert.W23ScopedD11H27045Cache.baseRank_66_30, Koala7000.Anchor25QCert.W23ScopedD11H27045Cache.tailRank_66_30)
  | 4 => (Koala7000.Anchor25QCert.W23ScopedD11H27045Cache.baseRank_66_30, Koala7000.Anchor25QCert.W23ScopedD11H27045Cache.tailRank_66_30)
  | 5 => (Koala7000.Anchor25QCert.W23ScopedD11H27045Cache.baseRank_88_43, Koala7000.Anchor25QCert.W23ScopedD11H27045Cache.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.W23ScopedD11H27045Cache.baseRank_156_77, Koala7000.Anchor25QCert.W23ScopedD11H27045Cache.tailRank_156_77)
private theorem hyT : ∀ i, i < 6 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.W23ScopedD11H27045Cache.rank_eq_156_77.symm
  | 1, _ => Koala7000.Anchor25QCert.W23ScopedD11H27045Cache.rank_eq_168_81.symm
  | 2, _ => Koala7000.Anchor25QCert.W23ScopedD11H27045Cache.rank_eq_156_77.symm
  | 3, _ => Koala7000.Anchor25QCert.W23ScopedD11H27045Cache.rank_eq_66_30.symm
  | 4, _ => Koala7000.Anchor25QCert.W23ScopedD11H27045Cache.rank_eq_66_30.symm
  | 5, _ => Koala7000.Anchor25QCert.W23ScopedD11H27045Cache.rank_eq_88_43.symm
  | k + 6, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (2670720, 775269560, 270802428, 267203271400)
  | 1 => (3239984, 993565628, 353424551, 361063216228)
  | 2 => (2670720, 775269560, 270802428, 267203271400)
  | 3 => (182373, 20314517, 7742746, 2664654197)
  | 4 => (182373, 20314517, 7742746, 2664654197)
  | 5 => (487784, 79655026, 27846962, 15450598174)
  | _ => (2670720, 775269560, 270802428, 267203271400)
private theorem hyS : ∀ i, i < 6 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.W23ScopedD11H27045Cache.groupStats_505_156_77.symm
  | 1, _ => Koala7000.Anchor25QCert.W23ScopedD11H27045Cache.groupStats_532_168_81.symm
  | 2, _ => Koala7000.Anchor25QCert.W23ScopedD11H27045Cache.groupStats_505_156_77.symm
  | 3, _ => Koala7000.Anchor25QCert.W23ScopedD11H27045Cache.groupStats_191_66_30.symm
  | 4, _ => Koala7000.Anchor25QCert.W23ScopedD11H27045Cache.groupStats_191_66_30.symm
  | 5, _ => Koala7000.Anchor25QCert.W23ScopedD11H27045Cache.groupStats_284_88_43.symm
  | k + 6, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.W23ScopedD11H27045Cache.baseRank_152_75, Koala7000.Anchor25QCert.W23ScopedD11H27045Cache.tailRank_152_75)
  | 1 => (Koala7000.Anchor25QCert.W23ScopedD11H27045Cache.baseRank_164_79, Koala7000.Anchor25QCert.W23ScopedD11H27045Cache.tailRank_164_79)
  | 2 => (Koala7000.Anchor25QCert.W23ScopedD11H27045Cache.baseRank_152_75, Koala7000.Anchor25QCert.W23ScopedD11H27045Cache.tailRank_152_75)
  | 3 => (Koala7000.Anchor25QCert.W23ScopedD11H27045Cache.baseRank_62_28, Koala7000.Anchor25QCert.W23ScopedD11H27045Cache.tailRank_62_28)
  | 4 => (Koala7000.Anchor25QCert.W23ScopedD11H27045Cache.baseRank_62_28, Koala7000.Anchor25QCert.W23ScopedD11H27045Cache.tailRank_62_28)
  | 5 => (Koala7000.Anchor25QCert.W23ScopedD11H27045Cache.baseRank_84_41, Koala7000.Anchor25QCert.W23ScopedD11H27045Cache.tailRank_84_41)
  | _ => (Koala7000.Anchor25QCert.W23ScopedD11H27045Cache.baseRank_152_75, Koala7000.Anchor25QCert.W23ScopedD11H27045Cache.tailRank_152_75)
private theorem hpT : ∀ i, decide (i < 6) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.W23ScopedD11H27045Cache.rank_eq_152_75.symm
  | 1, _ => Koala7000.Anchor25QCert.W23ScopedD11H27045Cache.rank_eq_164_79.symm
  | 2, _ => Koala7000.Anchor25QCert.W23ScopedD11H27045Cache.rank_eq_152_75.symm
  | 3, _ => Koala7000.Anchor25QCert.W23ScopedD11H27045Cache.rank_eq_62_28.symm
  | 4, _ => Koala7000.Anchor25QCert.W23ScopedD11H27045Cache.rank_eq_62_28.symm
  | 5, _ => Koala7000.Anchor25QCert.W23ScopedD11H27045Cache.rank_eq_84_41.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (2483832, 704963194, 245407230, 237645448534)
  | 1 => (3027200, 908746520, 322355440, 323373317960)
  | 2 => (2483832, 704963194, 245407230, 237645448534)
  | 3 => (152250, 15975085, 6067670, 1974711935)
  | 4 => (152250, 15975085, 6067670, 1974711935)
  | 5 => (428736, 67241174, 23363396, 12534686626)
  | _ => (2483832, 704963194, 245407230, 237645448534)
private theorem hpS : ∀ i, decide (i < 6) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.W23ScopedD11H27045Cache.groupStats_494_152_75.symm
  | 1, _ => Koala7000.Anchor25QCert.W23ScopedD11H27045Cache.groupStats_521_164_79.symm
  | 2, _ => Koala7000.Anchor25QCert.W23ScopedD11H27045Cache.groupStats_494_152_75.symm
  | 3, _ => Koala7000.Anchor25QCert.W23ScopedD11H27045Cache.groupStats_180_62_28.symm
  | 4, _ => Koala7000.Anchor25QCert.W23ScopedD11H27045Cache.groupStats_180_62_28.symm
  | 5, _ => Koala7000.Anchor25QCert.W23ScopedD11H27045Cache.groupStats_273_84_41.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 6 book 3350 3439 6950000 (532, 168, 81, 3500000) 11 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 6)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)

theorem witness {a lam : ℕ}
    (ha1 : 1 ≤ a) (ha2 : a ≤ aMax7014)
    (hlam : lamStartExact 11 4 3350 3439 ≤ lam) (hlim : lam ≤ 6950000) :
    CertWitness 3350 3439 6950000 (532, 168, 81, 3500000) 11 4 2 a lam :=
  covers_book (book := book) (by decide +kernel) tested ha1 ha2 hlam hlim

#print axioms witness

theorem quote {m : ℕ} (hlo : 3350 ≤ m) (hhi : m ≤ 3439) :
    Quote true m 11 4 2 (532, 168, 81, 3500000) :=
  quote_book (book := book) (by decide +kernel) hlo hhi (by decide) tested

#print axioms quote

end Koala7000.Anchor25QCert.W23ScopedD11H27045
