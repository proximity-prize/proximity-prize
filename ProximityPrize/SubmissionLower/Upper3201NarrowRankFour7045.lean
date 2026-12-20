import ProximityPrize.SubmissionLower.AnchorCover7024
import ProximityPrize.SubmissionLower.Upper3201DirectRankFour7045CacheBundle000
import ProximityPrize.SubmissionLower.Upper3201NarrowRankFour7045CachePart04

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.Upper3201NarrowRankFour7045

namespace d10r4h2At3201To3280
private def book : Nat → BankSpec
  | 0 => ⟨466, 136, 68, 2350000, 1703⟩
  | 1 => ⟨191, 60, 27, 2350000, 1120⟩
  | 2 => ⟨191, 60, 27, 2350000, 1269⟩
  | 3 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨466, 136, 68, 2350000, 1703⟩
private def bonds : List AQInterval := [⟨0, 429, 12, 1307426, 1632235, 27820239663, 17151730460, 0⟩, ⟨1, 171, 4, 1632236, 2351221, 12318305882, 12123018842, 0⟩, ⟨2, 187, 4, 2351222, 3070207, 0, 0, 0⟩, ⟨3, 268, 3, 3070208, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.baseRank_136_68, Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.tailRank_136_68)
  | 1 => (Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.baseRank_60_27, Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.tailRank_60_27)
  | 2 => (Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.baseRank_60_27, Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.tailRank_60_27)
  | 3 => (Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.baseRank_88_43, Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.baseRank_136_68, Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.tailRank_136_68)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.rank_eq_136_68.symm
  | 1, _ => Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.rank_eq_60_27.symm
  | 2, _ => Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.rank_eq_60_27.symm
  | 3, _ => Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.rank_eq_88_43.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1899639, 505315083, 168144858, 160370290521)
  | 1 => (154224, 16964878, 5963048, 2215853066)
  | 2 => (154224, 16964878, 5963048, 2215853066)
  | 3 => (487784, 79655026, 27846962, 15450598174)
  | _ => (1899639, 505315083, 168144858, 160370290521)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.groupStats_466_136_68.symm
  | 1, _ => Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.groupStats_191_60_27.symm
  | 2, _ => Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.groupStats_191_60_27.symm
  | 3, _ => Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.groupStats_284_88_43.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.baseRank_132_66, Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.tailRank_132_66)
  | 1 => (Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.baseRank_56_25, Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.tailRank_56_25)
  | 2 => (Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.baseRank_56_25, Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.tailRank_56_25)
  | 3 => (Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.baseRank_84_41, Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.tailRank_84_41)
  | _ => (Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.baseRank_132_66, Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.tailRank_132_66)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.rank_eq_132_66.symm
  | 1, _ => Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.rank_eq_56_25.symm
  | 2, _ => Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.rank_eq_56_25.symm
  | 3, _ => Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.rank_eq_84_41.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1755199, 456428053, 150811573, 141707212273)
  | 1 => (128128, 13330512, 4621006, 1649165232)
  | 2 => (128128, 13330512, 4621006, 1649165232)
  | 3 => (430584, 67747526, 23466555, 12673427074)
  | _ => (1755199, 456428053, 150811573, 141707212273)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.groupStats_456_132_66.symm
  | 1, _ => Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.groupStats_181_56_25.symm
  | 2, _ => Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.groupStats_181_56_25.symm
  | 3, _ => Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.groupStats_274_84_41.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 3201 3280 6950000 (505, 160, 78, 2350000) 10 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem quote {m : ℕ} (hl : 3201 ≤ m) (hh : m ≤ 3280) :
    Quote true m 10 4 2 (505, 160, 78, 2350000) :=
  quote_book (book := book) (by decide +kernel) hl hh (by decide) tested
end d10r4h2At3201To3280

namespace d11r4h1At3201To3280
private def book : Nat → BankSpec
  | 0 => ⟨505, 155, 76, 2350000, 660⟩
  | 1 => ⟨505, 155, 76, 2350000, 1858⟩
  | 2 => ⟨191, 66, 30, 2350000, 1463⟩
  | 3 => ⟨191, 66, 30, 2350000, 2257⟩
  | 4 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨505, 155, 76, 2350000, 660⟩
private def bonds : List AQInterval := [⟨0, 475, 13, 1438497, 1451767, 0, 0, 3⟩, ⟨1, 474, 13, 1451768, 1801566, 0, 0, 0⟩, ⟨2, 176, 4, 1801567, 2953342, 20623134577, 20391251266, 0⟩, ⟨3, 176, 4, 2953343, 3330092, 14001438546, 13578268883, 0⟩, ⟨4, 269, 3, 3330093, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.baseRank_155_76, Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.tailRank_155_76)
  | 1 => (Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.baseRank_155_76, Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.tailRank_155_76)
  | 2 => (Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.baseRank_66_30, Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.tailRank_66_30)
  | 3 => (Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.baseRank_66_30, Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.tailRank_66_30)
  | 4 => (Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.baseRank_88_43, Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.baseRank_155_76, Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.tailRank_155_76)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.rank_eq_155_76.symm
  | 1, _ => Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.rank_eq_155_76.symm
  | 2, _ => Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.rank_eq_66_30.symm
  | 3, _ => Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.rank_eq_66_30.symm
  | 4, _ => Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.rank_eq_88_43.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (2639560, 765607920, 265942754, 263805298680)
  | 1 => (2639560, 765607920, 265942754, 263805298680)
  | 2 => (182373, 20314517, 7742746, 2664654197)
  | 3 => (182373, 20314517, 7742746, 2664654197)
  | 4 => (487784, 79655026, 27846962, 15450598174)
  | _ => (2639560, 765607920, 265942754, 263805298680)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.groupStats_505_155_76.symm
  | 1, _ => Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.groupStats_505_155_76.symm
  | 2, _ => Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.groupStats_191_66_30.symm
  | 3, _ => Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.groupStats_191_66_30.symm
  | 4, _ => Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.groupStats_284_88_43.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.baseRank_151_75, Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.tailRank_151_75)
  | 1 => (Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.baseRank_151_75, Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.tailRank_151_75)
  | 2 => (Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.baseRank_62_29, Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.tailRank_62_29)
  | 3 => (Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.baseRank_62_29, Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.tailRank_62_29)
  | 4 => (Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.baseRank_84_42, Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.tailRank_84_42)
  | _ => (Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.baseRank_151_75, Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.tailRank_151_75)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.rank_eq_151_75.symm
  | 1, _ => Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.rank_eq_151_75.symm
  | 2, _ => Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.rank_eq_62_29.symm
  | 3, _ => Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.rank_eq_62_29.symm
  | 4, _ => Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.rank_eq_84_42.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (2454914, 696183180, 241011694, 234623840990)
  | 1 => (2454914, 696183180, 241011694, 234623840990)
  | 2 => (153000, 16054205, 6112660, 1984465505)
  | 3 => (153000, 16054205, 6112660, 1984465505)
  | 4 => (428968, 67277714, 23382884, 12541482254)
  | _ => (2454914, 696183180, 241011694, 234623840990)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.groupStats_494_151_75.symm
  | 1, _ => Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.groupStats_494_151_75.symm
  | 2, _ => Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.groupStats_180_62_29.symm
  | 3, _ => Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.groupStats_180_62_29.symm
  | 4, _ => Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.groupStats_273_84_42.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 3201 3280 6950000 (505, 160, 78, 2350000) 11 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem quote {m : ℕ} (hl : 3201 ≤ m) (hh : m ≤ 3280) :
    Quote true m 11 4 1 (505, 160, 78, 2350000) :=
  quote_book (book := book) (by decide +kernel) hl hh (by decide) tested
end d11r4h1At3201To3280

namespace d11r4h2At3201To3280
private def book : Nat → BankSpec
  | 0 => ⟨505, 155, 77, 2350000, 660⟩
  | 1 => ⟨505, 155, 77, 2350000, 1893⟩
  | 2 => ⟨191, 66, 30, 2350000, 1495⟩
  | 3 => ⟨191, 66, 30, 2350000, 2257⟩
  | 4 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨505, 155, 77, 2350000, 660⟩
private def bonds : List AQInterval := [⟨0, 477, 13, 1438497, 1451702, 0, 0, 3⟩, ⟨1, 474, 13, 1451703, 1801566, 0, 0, 0⟩, ⟨2, 176, 4, 1801567, 2965761, 15159384577, 14880221406, 0⟩, ⟨3, 177, 4, 2965762, 3342338, 10649375978, 10327865276, 0⟩, ⟨4, 269, 3, 3342339, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.baseRank_155_77, Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.tailRank_155_77)
  | 1 => (Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.baseRank_155_77, Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.tailRank_155_77)
  | 2 => (Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.baseRank_66_30, Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.tailRank_66_30)
  | 3 => (Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.baseRank_66_30, Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.tailRank_66_30)
  | 4 => (Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.baseRank_88_43, Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.baseRank_155_77, Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.tailRank_155_77)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.rank_eq_155_77.symm
  | 1, _ => Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.rank_eq_155_77.symm
  | 2, _ => Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.rank_eq_66_30.symm
  | 3, _ => Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.rank_eq_66_30.symm
  | 4, _ => Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.rank_eq_88_43.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (2640417, 765857521, 266075160, 263891107909)
  | 1 => (2640417, 765857521, 266075160, 263891107909)
  | 2 => (182373, 20314517, 7742746, 2664654197)
  | 3 => (182373, 20314517, 7742746, 2664654197)
  | 4 => (487784, 79655026, 27846962, 15450598174)
  | _ => (2640417, 765857521, 266075160, 263891107909)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.groupStats_505_155_77.symm
  | 1, _ => Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.groupStats_505_155_77.symm
  | 2, _ => Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.groupStats_191_66_30.symm
  | 3, _ => Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.groupStats_191_66_30.symm
  | 4, _ => Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.groupStats_284_88_43.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.baseRank_151_75, Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.tailRank_151_75)
  | 1 => (Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.baseRank_151_75, Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.tailRank_151_75)
  | 2 => (Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.baseRank_62_28, Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.tailRank_62_28)
  | 3 => (Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.baseRank_62_28, Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.tailRank_62_28)
  | 4 => (Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.baseRank_84_41, Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.tailRank_84_41)
  | _ => (Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.baseRank_151_75, Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.tailRank_151_75)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.rank_eq_151_75.symm
  | 1, _ => Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.rank_eq_151_75.symm
  | 2, _ => Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.rank_eq_62_28.symm
  | 3, _ => Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.rank_eq_62_28.symm
  | 4, _ => Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.rank_eq_84_41.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (2454914, 696183180, 241011694, 234623840990)
  | 1 => (2454914, 696183180, 241011694, 234623840990)
  | 2 => (152250, 15975085, 6067670, 1974711935)
  | 3 => (152250, 15975085, 6067670, 1974711935)
  | 4 => (428736, 67241174, 23363396, 12534686626)
  | _ => (2454914, 696183180, 241011694, 234623840990)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.groupStats_494_151_75.symm
  | 1, _ => Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.groupStats_494_151_75.symm
  | 2, _ => Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.groupStats_180_62_28.symm
  | 3, _ => Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.groupStats_180_62_28.symm
  | 4, _ => Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.groupStats_273_84_41.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 3201 3280 6950000 (505, 160, 78, 2350000) 11 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem quote {m : ℕ} (hl : 3201 ≤ m) (hh : m ≤ 3280) :
    Quote true m 11 4 2 (505, 160, 78, 2350000) :=
  quote_book (book := book) (by decide +kernel) hl hh (by decide) tested
end d11r4h2At3201To3280

namespace d12r4h1At3201To3280
private def book : Nat → BankSpec
  | 0 => ⟨466, 144, 72, 2350000, 610⟩
  | 1 => ⟨505, 160, 78, 2350000, 857⟩
  | 2 => ⟨505, 160, 78, 2350000, 1665⟩
  | 3 => ⟨191, 66, 30, 2350000, 1503⟩
  | 4 => ⟨191, 66, 30, 2350000, 2257⟩
  | 5 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨466, 144, 72, 2350000, 610⟩
private def bonds : List AQInterval := [⟨0, 446, 12, 1569568, 1582352, 0, 0, 3⟩, ⟨1, 484, 13, 1582353, 1652783, 67107016934, 49336151733, 0⟩, ⟨2, 484, 13, 1652784, 1864030, 0, 0, 0⟩, ⟨3, 177, 4, 1864031, 2967688, 21760530070, 21466354198, 0⟩, ⟨4, 176, 4, 2967689, 3328977, 4644953236, 4185971185, 0⟩, ⟨5, 271, 3, 3328978, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.baseRank_144_72, Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.tailRank_144_72)
  | 1 => (Koala7000.Anchor25QCert.Upper3201NarrowRankFour7045Cache.baseRank_160_78, Koala7000.Anchor25QCert.Upper3201NarrowRankFour7045Cache.tailRank_160_78)
  | 2 => (Koala7000.Anchor25QCert.Upper3201NarrowRankFour7045Cache.baseRank_160_78, Koala7000.Anchor25QCert.Upper3201NarrowRankFour7045Cache.tailRank_160_78)
  | 3 => (Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.baseRank_66_30, Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.tailRank_66_30)
  | 4 => (Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.baseRank_66_30, Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.tailRank_66_30)
  | 5 => (Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.baseRank_88_43, Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.baseRank_144_72, Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.tailRank_144_72)
private theorem hyT : ∀ i, i < 6 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.rank_eq_144_72.symm
  | 1, _ => Koala7000.Anchor25QCert.Upper3201NarrowRankFour7045Cache.rank_eq_160_78.symm
  | 2, _ => Koala7000.Anchor25QCert.Upper3201NarrowRankFour7045Cache.rank_eq_160_78.symm
  | 3, _ => Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.rank_eq_66_30.symm
  | 4, _ => Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.rank_eq_66_30.symm
  | 5, _ => Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.rank_eq_88_43.symm
  | k + 6, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (2104955, 563866819, 196997508, 179346924797)
  | 1 => (2793282, 813448306, 290227040, 280655022064)
  | 2 => (2793282, 813448306, 290227040, 280655022064)
  | 3 => (182373, 20314517, 7742746, 2664654197)
  | 4 => (182373, 20314517, 7742746, 2664654197)
  | 5 => (487784, 79655026, 27846962, 15450598174)
  | _ => (2104955, 563866819, 196997508, 179346924797)
private theorem hyS : ∀ i, i < 6 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.groupStats_466_144_72.symm
  | 1, _ => Koala7000.Anchor25QCert.Upper3201NarrowRankFour7045Cache.groupStats_505_160_78.symm
  | 2, _ => Koala7000.Anchor25QCert.Upper3201NarrowRankFour7045Cache.groupStats_505_160_78.symm
  | 3, _ => Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.groupStats_191_66_30.symm
  | 4, _ => Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.groupStats_191_66_30.symm
  | 5, _ => Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.groupStats_284_88_43.symm
  | k + 6, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.baseRank_140_71, Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.tailRank_140_71)
  | 1 => (Koala7000.Anchor25QCert.Upper3201NarrowRankFour7045Cache.baseRank_156_77, Koala7000.Anchor25QCert.Upper3201NarrowRankFour7045Cache.tailRank_156_77)
  | 2 => (Koala7000.Anchor25QCert.Upper3201NarrowRankFour7045Cache.baseRank_156_77, Koala7000.Anchor25QCert.Upper3201NarrowRankFour7045Cache.tailRank_156_77)
  | 3 => (Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.baseRank_62_29, Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.tailRank_62_29)
  | 4 => (Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.baseRank_62_29, Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.tailRank_62_29)
  | 5 => (Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.baseRank_84_42, Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.tailRank_84_42)
  | _ => (Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.baseRank_140_71, Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.tailRank_140_71)
private theorem hpT : ∀ i, decide (i < 6) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.rank_eq_140_71.symm
  | 1, _ => Koala7000.Anchor25QCert.Upper3201NarrowRankFour7045Cache.rank_eq_156_77.symm
  | 2, _ => Koala7000.Anchor25QCert.Upper3201NarrowRankFour7045Cache.rank_eq_156_77.symm
  | 3, _ => Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.rank_eq_62_29.symm
  | 4, _ => Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.rank_eq_62_29.symm
  | 5, _ => Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.rank_eq_84_42.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1940785, 506368450, 176586585, 156901528280)
  | 1 => (2595840, 737867000, 263027856, 248519800360)
  | 2 => (2595840, 737867000, 263027856, 248519800360)
  | 3 => (151980, 15870605, 6070745, 1951417505)
  | 4 => (151980, 15870605, 6070745, 1951417505)
  | 5 => (427119, 66772937, 23279641, 12403678133)
  | _ => (1940785, 506368450, 176586585, 156901528280)
private theorem hpS : ∀ i, decide (i < 6) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.groupStats_454_140_71.symm
  | 1, _ => Koala7000.Anchor25QCert.Upper3201NarrowRankFour7045Cache.groupStats_493_156_77.symm
  | 2, _ => Koala7000.Anchor25QCert.Upper3201NarrowRankFour7045Cache.groupStats_493_156_77.symm
  | 3, _ => Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.groupStats_179_62_29.symm
  | 4, _ => Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.groupStats_179_62_29.symm
  | 5, _ => Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.groupStats_272_84_42.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 6 book 3201 3280 6950000 (505, 160, 78, 2350000) 12 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 6)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem quote {m : ℕ} (hl : 3201 ≤ m) (hh : m ≤ 3280) :
    Quote true m 12 4 1 (505, 160, 78, 2350000) :=
  quote_book (book := book) (by decide +kernel) hl hh (by decide) tested
end d12r4h1At3201To3280

namespace d12r4h2At3201To3280
private def book : Nat → BankSpec
  | 0 => ⟨466, 144, 72, 2350000, 610⟩
  | 1 => ⟨505, 160, 78, 2350000, 850⟩
  | 2 => ⟨505, 160, 78, 2350000, 1706⟩
  | 3 => ⟨191, 66, 30, 2350000, 1513⟩
  | 4 => ⟨191, 66, 30, 2350000, 2257⟩
  | 5 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨466, 144, 72, 2350000, 610⟩
private def bonds : List AQInterval := [⟨0, 447, 12, 1569568, 1582347, 0, 0, 3⟩, ⟨1, 484, 13, 1582348, 1650776, 27275387334, 9512810502, 0⟩, ⟨2, 484, 13, 1650777, 1855812, 0, 0, 0⟩, ⟨3, 177, 4, 1855813, 2960244, 16238030070, 15939782388, 0⟩, ⟨4, 177, 4, 2960245, 3319660, 4881305258, 4578917196, 0⟩, ⟨5, 271, 3, 3319661, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.baseRank_144_72, Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.tailRank_144_72)
  | 1 => (Koala7000.Anchor25QCert.Upper3201NarrowRankFour7045Cache.baseRank_160_78, Koala7000.Anchor25QCert.Upper3201NarrowRankFour7045Cache.tailRank_160_78)
  | 2 => (Koala7000.Anchor25QCert.Upper3201NarrowRankFour7045Cache.baseRank_160_78, Koala7000.Anchor25QCert.Upper3201NarrowRankFour7045Cache.tailRank_160_78)
  | 3 => (Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.baseRank_66_30, Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.tailRank_66_30)
  | 4 => (Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.baseRank_66_30, Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.tailRank_66_30)
  | 5 => (Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.baseRank_88_43, Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.baseRank_144_72, Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.tailRank_144_72)
private theorem hyT : ∀ i, i < 6 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.rank_eq_144_72.symm
  | 1, _ => Koala7000.Anchor25QCert.Upper3201NarrowRankFour7045Cache.rank_eq_160_78.symm
  | 2, _ => Koala7000.Anchor25QCert.Upper3201NarrowRankFour7045Cache.rank_eq_160_78.symm
  | 3, _ => Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.rank_eq_66_30.symm
  | 4, _ => Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.rank_eq_66_30.symm
  | 5, _ => Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.rank_eq_88_43.symm
  | k + 6, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (2104955, 563866819, 196997508, 179346924797)
  | 1 => (2793282, 813448306, 290227040, 280655022064)
  | 2 => (2793282, 813448306, 290227040, 280655022064)
  | 3 => (182373, 20314517, 7742746, 2664654197)
  | 4 => (182373, 20314517, 7742746, 2664654197)
  | 5 => (487784, 79655026, 27846962, 15450598174)
  | _ => (2104955, 563866819, 196997508, 179346924797)
private theorem hyS : ∀ i, i < 6 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.groupStats_466_144_72.symm
  | 1, _ => Koala7000.Anchor25QCert.Upper3201NarrowRankFour7045Cache.groupStats_505_160_78.symm
  | 2, _ => Koala7000.Anchor25QCert.Upper3201NarrowRankFour7045Cache.groupStats_505_160_78.symm
  | 3, _ => Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.groupStats_191_66_30.symm
  | 4, _ => Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.groupStats_191_66_30.symm
  | 5, _ => Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.groupStats_284_88_43.symm
  | k + 6, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.baseRank_140_70, Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.tailRank_140_70)
  | 1 => (Koala7000.Anchor25QCert.Upper3201NarrowRankFour7045Cache.baseRank_156_76, Koala7000.Anchor25QCert.Upper3201NarrowRankFour7045Cache.tailRank_156_76)
  | 2 => (Koala7000.Anchor25QCert.Upper3201NarrowRankFour7045Cache.baseRank_156_76, Koala7000.Anchor25QCert.Upper3201NarrowRankFour7045Cache.tailRank_156_76)
  | 3 => (Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.baseRank_62_28, Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.tailRank_62_28)
  | 4 => (Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.baseRank_62_28, Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.tailRank_62_28)
  | 5 => (Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.baseRank_84_41, Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.tailRank_84_41)
  | _ => (Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.baseRank_140_70, Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.tailRank_140_70)
private theorem hpT : ∀ i, decide (i < 6) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.rank_eq_140_70.symm
  | 1, _ => Koala7000.Anchor25QCert.Upper3201NarrowRankFour7045Cache.rank_eq_156_76.symm
  | 2, _ => Koala7000.Anchor25QCert.Upper3201NarrowRankFour7045Cache.rank_eq_156_76.symm
  | 3, _ => Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.rank_eq_62_28.symm
  | 4, _ => Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.rank_eq_62_28.symm
  | 5, _ => Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.rank_eq_84_41.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1940785, 506368450, 176586585, 156901528280)
  | 1 => (2594592, 737510697, 262834418, 248400078003)
  | 2 => (2594592, 737510697, 262834418, 248400078003)
  | 3 => (151235, 15792385, 6026055, 1941825935)
  | 4 => (151235, 15792385, 6026055, 1941825935)
  | 5 => (426888, 66736670, 23260237, 12396957034)
  | _ => (1940785, 506368450, 176586585, 156901528280)
private theorem hpS : ∀ i, decide (i < 6) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.groupStats_454_140_70.symm
  | 1, _ => Koala7000.Anchor25QCert.Upper3201NarrowRankFour7045Cache.groupStats_493_156_76.symm
  | 2, _ => Koala7000.Anchor25QCert.Upper3201NarrowRankFour7045Cache.groupStats_493_156_76.symm
  | 3, _ => Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.groupStats_179_62_28.symm
  | 4, _ => Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.groupStats_179_62_28.symm
  | 5, _ => Koala7000.Anchor25QCert.Upper3201DirectRankFour7045Cache.groupStats_272_84_41.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 6 book 3201 3280 6950000 (505, 160, 78, 2350000) 12 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 6)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem quote {m : ℕ} (hl : 3201 ≤ m) (hh : m ≤ 3280) :
    Quote true m 12 4 2 (505, 160, 78, 2350000) :=
  quote_book (book := book) (by decide +kernel) hl hh (by decide) tested
end d12r4h2At3201To3280


end Koala7000.Anchor25QCert.Upper3201NarrowRankFour7045
