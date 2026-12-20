import ProximityPrize.SubmissionLower.AnchorCover7024
import ProximityPrize.SubmissionLower.W23ScopedD12H27045CacheBundle000

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.W23ScopedD12H27045

private def book : Nat → BankSpec
  | 0 => ⟨550, 175, 80, 4600000, 725⟩
  | 1 => ⟨517, 166, 76, 3200000, 683⟩
  | 2 => ⟨520, 166, 79, 2350000, 1679⟩
  | 3 => ⟨191, 66, 30, 2350000, 2009⟩
  | 4 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨550, 175, 80, 4600000, 725⟩
private def bonds : List AQInterval := [⟨0, 527, 14, 1569409, 1627281, 250768995759, 226068143665, 0⟩, ⟨1, 495, 13, 1627282, 1639486, 0, 0, 0⟩, ⟨2, 489, 13, 1639487, 1824156, 0, 0, 0⟩, ⟨3, 172, 4, 1824157, 3214494, 10306652732, 10085793926, 0⟩, ⟨4, 271, 3, 3214495, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.W23ScopedD12H27045Cache.baseRank_175_80, Koala7000.Anchor25QCert.W23ScopedD12H27045Cache.tailRank_175_80)
  | 1 => (Koala7000.Anchor25QCert.W23ScopedD12H27045Cache.baseRank_166_76, Koala7000.Anchor25QCert.W23ScopedD12H27045Cache.tailRank_166_76)
  | 2 => (Koala7000.Anchor25QCert.W23ScopedD12H27045Cache.baseRank_166_79, Koala7000.Anchor25QCert.W23ScopedD12H27045Cache.tailRank_166_79)
  | 3 => (Koala7000.Anchor25QCert.W23ScopedD12H27045Cache.baseRank_66_30, Koala7000.Anchor25QCert.W23ScopedD12H27045Cache.tailRank_66_30)
  | 4 => (Koala7000.Anchor25QCert.W23ScopedD12H27045Cache.baseRank_88_43, Koala7000.Anchor25QCert.W23ScopedD12H27045Cache.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.W23ScopedD12H27045Cache.baseRank_175_80, Koala7000.Anchor25QCert.W23ScopedD12H27045Cache.tailRank_175_80)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.W23ScopedD12H27045Cache.rank_eq_175_80.symm
  | 1, _ => Koala7000.Anchor25QCert.W23ScopedD12H27045Cache.rank_eq_166_76.symm
  | 2, _ => Koala7000.Anchor25QCert.W23ScopedD12H27045Cache.rank_eq_166_79.symm
  | 3, _ => Koala7000.Anchor25QCert.W23ScopedD12H27045Cache.rank_eq_66_30.symm
  | 4, _ => Koala7000.Anchor25QCert.W23ScopedD12H27045Cache.rank_eq_88_43.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (3604176, 1143720000, 408262680, 429824718000)
  | 1 => (3048045, 910265356, 327424097, 321703211830)
  | 2 => (3083520, 925532960, 332064400, 328910410400)
  | 3 => (182373, 20314517, 7742746, 2664654197)
  | 4 => (487784, 79655026, 27846962, 15450598174)
  | _ => (3604176, 1143720000, 408262680, 429824718000)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.W23ScopedD12H27045Cache.groupStats_550_175_80.symm
  | 1, _ => Koala7000.Anchor25QCert.W23ScopedD12H27045Cache.groupStats_517_166_76.symm
  | 2, _ => Koala7000.Anchor25QCert.W23ScopedD12H27045Cache.groupStats_520_166_79.symm
  | 3, _ => Koala7000.Anchor25QCert.W23ScopedD12H27045Cache.groupStats_191_66_30.symm
  | 4, _ => Koala7000.Anchor25QCert.W23ScopedD12H27045Cache.groupStats_284_88_43.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.W23ScopedD12H27045Cache.baseRank_171_78, Koala7000.Anchor25QCert.W23ScopedD12H27045Cache.tailRank_171_78)
  | 1 => (Koala7000.Anchor25QCert.W23ScopedD12H27045Cache.baseRank_162_74, Koala7000.Anchor25QCert.W23ScopedD12H27045Cache.tailRank_162_74)
  | 2 => (Koala7000.Anchor25QCert.W23ScopedD12H27045Cache.baseRank_162_77, Koala7000.Anchor25QCert.W23ScopedD12H27045Cache.tailRank_162_77)
  | 3 => (Koala7000.Anchor25QCert.W23ScopedD12H27045Cache.baseRank_62_28, Koala7000.Anchor25QCert.W23ScopedD12H27045Cache.tailRank_62_28)
  | 4 => (Koala7000.Anchor25QCert.W23ScopedD12H27045Cache.baseRank_84_41, Koala7000.Anchor25QCert.W23ScopedD12H27045Cache.tailRank_84_41)
  | _ => (Koala7000.Anchor25QCert.W23ScopedD12H27045Cache.baseRank_171_78, Koala7000.Anchor25QCert.W23ScopedD12H27045Cache.tailRank_171_78)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.W23ScopedD12H27045Cache.rank_eq_171_78.symm
  | 1, _ => Koala7000.Anchor25QCert.W23ScopedD12H27045Cache.rank_eq_162_74.symm
  | 2, _ => Koala7000.Anchor25QCert.W23ScopedD12H27045Cache.rank_eq_162_77.symm
  | 3, _ => Koala7000.Anchor25QCert.W23ScopedD12H27045Cache.rank_eq_62_28.symm
  | 4, _ => Koala7000.Anchor25QCert.W23ScopedD12H27045Cache.rank_eq_84_41.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (3367691, 1045213213, 372689057, 384223367549)
  | 1 => (2836875, 827437450, 297339900, 285637049450)
  | 2 => (2871024, 841749467, 301707354, 292225025131)
  | 3 => (151235, 15792385, 6026055, 1941825935)
  | 4 => (426888, 66736670, 23260237, 12396957034)
  | _ => (3367691, 1045213213, 372689057, 384223367549)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.W23ScopedD12H27045Cache.groupStats_538_171_78.symm
  | 1, _ => Koala7000.Anchor25QCert.W23ScopedD12H27045Cache.groupStats_505_162_74.symm
  | 2, _ => Koala7000.Anchor25QCert.W23ScopedD12H27045Cache.groupStats_508_162_77.symm
  | 3, _ => Koala7000.Anchor25QCert.W23ScopedD12H27045Cache.groupStats_179_62_28.symm
  | 4, _ => Koala7000.Anchor25QCert.W23ScopedD12H27045Cache.groupStats_272_84_41.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 3350 3439 6950000 (550, 175, 80, 4600000) 12 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)

theorem witness {a lam : ℕ}
    (ha1 : 1 ≤ a) (ha2 : a ≤ aMax7014)
    (hlam : lamStartExact 12 4 3350 3439 ≤ lam) (hlim : lam ≤ 6950000) :
    CertWitness 3350 3439 6950000 (550, 175, 80, 4600000) 12 4 2 a lam :=
  covers_book (book := book) (by decide +kernel) tested ha1 ha2 hlam hlim

#print axioms witness

theorem quote {m : ℕ} (hlo : 3350 ≤ m) (hhi : m ≤ 3439) :
    Quote true m 12 4 2 (550, 175, 80, 4600000) :=
  quote_book (book := book) (by decide +kernel) hlo hhi (by decide) tested

#print axioms quote

end Koala7000.Anchor25QCert.W23ScopedD12H27045
