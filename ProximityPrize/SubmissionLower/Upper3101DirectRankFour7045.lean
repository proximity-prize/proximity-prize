import ProximityPrize.SubmissionLower.AnchorCover7024
import ProximityPrize.SubmissionLower.Upper3101DirectRankFour7045CacheBundle000

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.Upper3101DirectRankFour7045

namespace d11r4h1At3101To3200
private def book : Nat → BankSpec
  | 0 => ⟨466, 144, 71, 2350000, 610⟩
  | 1 => ⟨466, 144, 71, 2350000, 1672⟩
  | 2 => ⟨191, 66, 30, 2350000, 1503⟩
  | 3 => ⟨191, 66, 30, 2350000, 2257⟩
  | 4 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨466, 144, 71, 2350000, 610⟩
private def bonds : List AQInterval := [⟨0, 440, 12, 1438577, 1451413, 0, 0, 3⟩, ⟨1, 439, 12, 1451414, 1801566, 0, 0, 0⟩, ⟨2, 176, 4, 1801567, 2953404, 20623134577, 20274584070, 0⟩, ⟨3, 176, 4, 2953405, 3330092, 14001438546, 13578268883, 0⟩, ⟨4, 269, 3, 3330093, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.baseRank_144_71, Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.tailRank_144_71)
  | 1 => (Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.baseRank_144_71, Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.tailRank_144_71)
  | 2 => (Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.baseRank_66_30, Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.tailRank_66_30)
  | 3 => (Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.baseRank_66_30, Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.tailRank_66_30)
  | 4 => (Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.baseRank_88_43, Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.baseRank_144_71, Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.tailRank_144_71)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.rank_eq_144_71.symm
  | 1, _ => Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.rank_eq_144_71.symm
  | 2, _ => Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.rank_eq_66_30.symm
  | 3, _ => Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.rank_eq_66_30.symm
  | 4, _ => Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.rank_eq_88_43.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (2104560, 563760564, 196940628, 179313206412)
  | 1 => (2104560, 563760564, 196940628, 179313206412)
  | 2 => (182373, 20314517, 7742746, 2664654197)
  | 3 => (182373, 20314517, 7742746, 2664654197)
  | 4 => (487784, 79655026, 27846962, 15450598174)
  | _ => (2104560, 563760564, 196940628, 179313206412)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.groupStats_466_144_71.symm
  | 1, _ => Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.groupStats_466_144_71.symm
  | 2, _ => Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.groupStats_191_66_30.symm
  | 3, _ => Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.groupStats_191_66_30.symm
  | 4, _ => Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.groupStats_284_88_43.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.baseRank_140_70, Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.tailRank_140_70)
  | 1 => (Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.baseRank_140_70, Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.tailRank_140_70)
  | 2 => (Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.baseRank_62_29, Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.tailRank_62_29)
  | 3 => (Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.baseRank_62_29, Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.tailRank_62_29)
  | 4 => (Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.baseRank_84_42, Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.tailRank_84_42)
  | _ => (Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.baseRank_140_70, Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.tailRank_140_70)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.rank_eq_140_70.symm
  | 1, _ => Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.rank_eq_140_70.symm
  | 2, _ => Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.rank_eq_62_29.symm
  | 3, _ => Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.rank_eq_62_29.symm
  | 4, _ => Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.rank_eq_84_42.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1945826, 508662105, 177056250, 157945141305)
  | 1 => (1945826, 508662105, 177056250, 157945141305)
  | 2 => (153000, 16054205, 6112660, 1984465505)
  | 3 => (153000, 16054205, 6112660, 1984465505)
  | 4 => (428968, 67277714, 23382884, 12541482254)
  | _ => (1945826, 508662105, 177056250, 157945141305)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.groupStats_455_140_70.symm
  | 1, _ => Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.groupStats_455_140_70.symm
  | 2, _ => Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.groupStats_180_62_29.symm
  | 3, _ => Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.groupStats_180_62_29.symm
  | 4, _ => Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.groupStats_273_84_42.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 3101 3200 6950000 (466, 148, 74, 2350000) 11 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem quote {m : ℕ} (hl : 3101 ≤ m) (hh : m ≤ 3200) :
    Quote true m 11 4 1 (466, 148, 74, 2350000) :=
  quote_book (book := book) (by decide +kernel) hl hh (by decide) tested
end d11r4h1At3101To3200

namespace d11r4h2At3101To3200
private def book : Nat → BankSpec
  | 0 => ⟨466, 144, 72, 2350000, 1710⟩
  | 1 => ⟨466, 144, 72, 2350000, 1632⟩
  | 2 => ⟨191, 66, 30, 2350000, 1538⟩
  | 3 => ⟨191, 66, 30, 2350000, 2257⟩
  | 4 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨466, 144, 72, 2350000, 1710⟩
private def bonds : List AQInterval := [⟨0, 440, 12, 1438577, 1451351, 0, 0, 3⟩, ⟨1, 440, 12, 1451352, 1801566, 0, 0, 0⟩, ⟨2, 176, 4, 1801567, 2966570, 15159384577, 14928638191, 0⟩, ⟨3, 177, 4, 2966571, 3342338, 10649375978, 10327865276, 0⟩, ⟨4, 269, 3, 3342339, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.baseRank_144_72, Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.tailRank_144_72)
  | 1 => (Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.baseRank_144_72, Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.tailRank_144_72)
  | 2 => (Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.baseRank_66_30, Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.tailRank_66_30)
  | 3 => (Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.baseRank_66_30, Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.tailRank_66_30)
  | 4 => (Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.baseRank_88_43, Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.baseRank_144_72, Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.tailRank_144_72)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.rank_eq_144_72.symm
  | 1, _ => Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.rank_eq_144_72.symm
  | 2, _ => Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.rank_eq_66_30.symm
  | 3, _ => Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.rank_eq_66_30.symm
  | 4, _ => Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.rank_eq_88_43.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (2104955, 563866819, 196997508, 179346924797)
  | 1 => (2104955, 563866819, 196997508, 179346924797)
  | 2 => (182373, 20314517, 7742746, 2664654197)
  | 3 => (182373, 20314517, 7742746, 2664654197)
  | 4 => (487784, 79655026, 27846962, 15450598174)
  | _ => (2104955, 563866819, 196997508, 179346924797)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.groupStats_466_144_72.symm
  | 1, _ => Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.groupStats_466_144_72.symm
  | 2, _ => Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.groupStats_191_66_30.symm
  | 3, _ => Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.groupStats_191_66_30.symm
  | 4, _ => Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.groupStats_284_88_43.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.baseRank_140_70, Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.tailRank_140_70)
  | 1 => (Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.baseRank_140_70, Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.tailRank_140_70)
  | 2 => (Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.baseRank_62_28, Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.tailRank_62_28)
  | 3 => (Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.baseRank_62_28, Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.tailRank_62_28)
  | 4 => (Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.baseRank_84_41, Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.tailRank_84_41)
  | _ => (Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.baseRank_140_70, Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.tailRank_140_70)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.rank_eq_140_70.symm
  | 1, _ => Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.rank_eq_140_70.symm
  | 2, _ => Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.rank_eq_62_28.symm
  | 3, _ => Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.rank_eq_62_28.symm
  | 4, _ => Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.rank_eq_84_41.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1945826, 508662105, 177056250, 157945141305)
  | 1 => (1945826, 508662105, 177056250, 157945141305)
  | 2 => (152250, 15975085, 6067670, 1974711935)
  | 3 => (152250, 15975085, 6067670, 1974711935)
  | 4 => (428736, 67241174, 23363396, 12534686626)
  | _ => (1945826, 508662105, 177056250, 157945141305)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.groupStats_455_140_70.symm
  | 1, _ => Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.groupStats_455_140_70.symm
  | 2, _ => Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.groupStats_180_62_28.symm
  | 3, _ => Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.groupStats_180_62_28.symm
  | 4, _ => Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.groupStats_273_84_41.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 3101 3200 6950000 (466, 148, 74, 2350000) 11 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem quote {m : ℕ} (hl : 3101 ≤ m) (hh : m ≤ 3200) :
    Quote true m 11 4 2 (466, 148, 74, 2350000) :=
  quote_book (book := book) (by decide +kernel) hl hh (by decide) tested
end d11r4h2At3101To3200

namespace d12r4h1At3101To3200
private def book : Nat → BankSpec
  | 0 => ⟨461, 148, 72, 2350000, 609⟩
  | 1 => ⟨480, 154, 75, 2350000, 634⟩
  | 2 => ⟨480, 154, 75, 2350000, 658⟩
  | 3 => ⟨480, 154, 75, 2350000, 676⟩
  | 4 => ⟨480, 154, 75, 2350000, 821⟩
  | 5 => ⟨480, 154, 75, 2350000, 1149⟩
  | 6 => ⟨461, 148, 72, 2350000, 1215⟩
  | 7 => ⟨191, 66, 30, 2350000, 1151⟩
  | 8 => ⟨191, 66, 30, 2350000, 1289⟩
  | 9 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨461, 148, 72, 2350000, 609⟩
private def bonds : List AQInterval := [⟨0, 442, 12, 1569648, 1588046, 75402940097, 66604853564, 0⟩, ⟨0, 443, 12, 1588047, 1597246, 79463674349, 70632592052, 0⟩, ⟨0, 444, 12, 1597247, 1598396, 83505608719, 74641592272, 0⟩, ⟨1, 457, 12, 1598397, 1599546, 235628300221, 225652673326, 0⟩, ⟨2, 456, 12, 1599547, 1601846, 230874321359, 220934470193, 0⟩, ⟨3, 456, 12, 1601847, 1606445, 230874321359, 220934470193, 0⟩, ⟨4, 456, 12, 1606446, 1643243, 230874321359, 216894786739, 0⟩, ⟨5, 453, 12, 1643244, 1716839, 0, 0, 0⟩, ⟨6, 436, 11, 1716840, 1864030, 150769452821, 139421401696, 0⟩, ⟨7, 176, 4, 1864031, 2596504, 20510334577, 20237049028, 0⟩, ⟨8, 192, 4, 2596505, 3328977, 0, 0, 0⟩, ⟨9, 271, 3, 3328978, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.baseRank_148_72, Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.tailRank_148_72)
  | 1 => (Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.baseRank_154_75, Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.tailRank_154_75)
  | 2 => (Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.baseRank_154_75, Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.tailRank_154_75)
  | 3 => (Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.baseRank_154_75, Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.tailRank_154_75)
  | 4 => (Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.baseRank_154_75, Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.tailRank_154_75)
  | 5 => (Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.baseRank_154_75, Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.tailRank_154_75)
  | 6 => (Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.baseRank_148_72, Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.tailRank_148_72)
  | 7 => (Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.baseRank_66_30, Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.tailRank_66_30)
  | 8 => (Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.baseRank_66_30, Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.tailRank_66_30)
  | 9 => (Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.baseRank_88_43, Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.baseRank_148_72, Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.tailRank_148_72)
private theorem hyT : ∀ i, i < 10 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.rank_eq_148_72.symm
  | 1, _ => Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.rank_eq_154_75.symm
  | 2, _ => Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.rank_eq_154_75.symm
  | 3, _ => Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.rank_eq_154_75.symm
  | 4, _ => Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.rank_eq_154_75.symm
  | 5, _ => Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.rank_eq_154_75.symm
  | 6, _ => Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.rank_eq_148_72.symm
  | 7, _ => Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.rank_eq_66_30.symm
  | 8, _ => Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.rank_eq_66_30.symm
  | 9, _ => Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.rank_eq_88_43.symm
  | k + 10, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (2180948, 580767341, 209480070, 183033469619)
  | 1 => (2456320, 681001040, 245527880, 223454864080)
  | 2 => (2456320, 681001040, 245527880, 223454864080)
  | 3 => (2456320, 681001040, 245527880, 223454864080)
  | 4 => (2456320, 681001040, 245527880, 223454864080)
  | 5 => (2456320, 681001040, 245527880, 223454864080)
  | 6 => (2180948, 580767341, 209480070, 183033469619)
  | 7 => (182373, 20314517, 7742746, 2664654197)
  | 8 => (182373, 20314517, 7742746, 2664654197)
  | 9 => (487784, 79655026, 27846962, 15450598174)
  | _ => (2180948, 580767341, 209480070, 183033469619)
private theorem hyS : ∀ i, i < 10 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.groupStats_461_148_72.symm
  | 1, _ => Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.groupStats_480_154_75.symm
  | 2, _ => Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.groupStats_480_154_75.symm
  | 3, _ => Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.groupStats_480_154_75.symm
  | 4, _ => Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.groupStats_480_154_75.symm
  | 5, _ => Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.groupStats_480_154_75.symm
  | 6, _ => Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.groupStats_461_148_72.symm
  | 7, _ => Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.groupStats_191_66_30.symm
  | 8, _ => Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.groupStats_191_66_30.symm
  | 9, _ => Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.groupStats_284_88_43.symm
  | k + 10, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.baseRank_144_71, Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.tailRank_144_71)
  | 1 => (Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.baseRank_150_74, Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.tailRank_150_74)
  | 2 => (Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.baseRank_150_74, Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.tailRank_150_74)
  | 3 => (Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.baseRank_150_74, Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.tailRank_150_74)
  | 4 => (Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.baseRank_150_74, Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.tailRank_150_74)
  | 5 => (Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.baseRank_150_74, Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.tailRank_150_74)
  | 6 => (Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.baseRank_144_71, Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.tailRank_144_71)
  | 7 => (Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.baseRank_62_29, Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.tailRank_62_29)
  | 8 => (Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.baseRank_62_29, Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.tailRank_62_29)
  | 9 => (Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.baseRank_84_42, Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.tailRank_84_42)
  | _ => (Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.baseRank_144_71, Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.tailRank_144_71)
private theorem hpT : ∀ i, decide (i < 10) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.rank_eq_144_71.symm
  | 1, _ => Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.rank_eq_150_74.symm
  | 2, _ => Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.rank_eq_150_74.symm
  | 3, _ => Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.rank_eq_150_74.symm
  | 4, _ => Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.rank_eq_150_74.symm
  | 5, _ => Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.rank_eq_150_74.symm
  | 6, _ => Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.rank_eq_144_71.symm
  | 7, _ => Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.rank_eq_62_29.symm
  | 8, _ => Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.rank_eq_62_29.symm
  | 9, _ => Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.rank_eq_84_42.symm
  | k + 10, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (2013984, 522276756, 188261040, 160311448524)
  | 1 => (2275350, 614977825, 221581600, 196741489175)
  | 2 => (2275350, 614977825, 221581600, 196741489175)
  | 3 => (2275350, 614977825, 221581600, 196741489175)
  | 4 => (2275350, 614977825, 221581600, 196741489175)
  | 5 => (2275350, 614977825, 221581600, 196741489175)
  | 6 => (2013984, 522276756, 188261040, 160311448524)
  | 7 => (151980, 15870605, 6070745, 1951417505)
  | 8 => (151980, 15870605, 6070745, 1951417505)
  | 9 => (427119, 66772937, 23279641, 12403678133)
  | _ => (2013984, 522276756, 188261040, 160311448524)
private theorem hpS : ∀ i, decide (i < 10) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 4) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.groupStats_449_144_71.symm
  | 1, _ => Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.groupStats_468_150_74.symm
  | 2, _ => Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.groupStats_468_150_74.symm
  | 3, _ => Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.groupStats_468_150_74.symm
  | 4, _ => Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.groupStats_468_150_74.symm
  | 5, _ => Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.groupStats_468_150_74.symm
  | 6, _ => Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.groupStats_449_144_71.symm
  | 7, _ => Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.groupStats_179_62_29.symm
  | 8, _ => Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.groupStats_179_62_29.symm
  | 9, _ => Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.groupStats_272_84_42.symm
  | k + 10, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 10 book 3101 3200 6950000 (480, 154, 75, 2350000) 12 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 10)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem quote {m : ℕ} (hl : 3101 ≤ m) (hh : m ≤ 3200) :
    Quote true m 12 4 1 (480, 154, 75, 2350000) :=
  quote_book (book := book) (by decide +kernel) hl hh (by decide) tested
end d12r4h1At3101To3200

namespace d12r4h2At3101To3200
private def book : Nat → BankSpec
  | 0 => ⟨480, 154, 73, 2350000, 1664⟩
  | 1 => ⟨191, 66, 30, 2350000, 1158⟩
  | 2 => ⟨191, 66, 30, 2350000, 1324⟩
  | 3 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨480, 154, 73, 2350000, 1664⟩
private def bonds : List AQInterval := [⟨0, 457, 12, 1569648, 1855812, 199677639626, 185250845866, 0⟩, ⟨1, 176, 4, 1855813, 2587736, 15046584577, 14815861663, 0⟩, ⟨2, 192, 4, 2587737, 3319660, 0, 0, 0⟩, ⟨3, 271, 3, 3319661, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.baseRank_154_73, Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.tailRank_154_73)
  | 1 => (Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.baseRank_66_30, Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.tailRank_66_30)
  | 2 => (Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.baseRank_66_30, Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.tailRank_66_30)
  | 3 => (Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.baseRank_88_43, Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.baseRank_154_73, Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.tailRank_154_73)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.rank_eq_154_73.symm
  | 1, _ => Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.rank_eq_66_30.symm
  | 2, _ => Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.rank_eq_66_30.symm
  | 3, _ => Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.rank_eq_88_43.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (2451472, 679650891, 244793850, 223012906339)
  | 1 => (182373, 20314517, 7742746, 2664654197)
  | 2 => (182373, 20314517, 7742746, 2664654197)
  | 3 => (487784, 79655026, 27846962, 15450598174)
  | _ => (2451472, 679650891, 244793850, 223012906339)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.groupStats_480_154_73.symm
  | 1, _ => Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.groupStats_191_66_30.symm
  | 2, _ => Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.groupStats_191_66_30.symm
  | 3, _ => Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.groupStats_284_88_43.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.baseRank_150_71, Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.tailRank_150_71)
  | 1 => (Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.baseRank_62_28, Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.tailRank_62_28)
  | 2 => (Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.baseRank_62_28, Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.tailRank_62_28)
  | 3 => (Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.baseRank_84_41, Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.tailRank_84_41)
  | _ => (Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.baseRank_150_71, Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.tailRank_150_71)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.rank_eq_150_71.symm
  | 1, _ => Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.rank_eq_62_28.symm
  | 2, _ => Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.rank_eq_62_28.symm
  | 3, _ => Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.rank_eq_84_41.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (2269440, 613373280, 220708536, 196229399520)
  | 1 => (151235, 15792385, 6026055, 1941825935)
  | 2 => (151235, 15792385, 6026055, 1941825935)
  | 3 => (426888, 66736670, 23260237, 12396957034)
  | _ => (2269440, 613373280, 220708536, 196229399520)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.groupStats_468_150_71.symm
  | 1, _ => Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.groupStats_179_62_28.symm
  | 2, _ => Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.groupStats_179_62_28.symm
  | 3, _ => Koala7000.Anchor25QCert.Upper3101DirectRankFour7045Cache.groupStats_272_84_41.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 3101 3200 6950000 (480, 154, 75, 2350000) 12 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem quote {m : ℕ} (hl : 3101 ≤ m) (hh : m ≤ 3200) :
    Quote true m 12 4 2 (480, 154, 75, 2350000) :=
  quote_book (book := book) (by decide +kernel) hl hh (by decide) tested
end d12r4h2At3101To3200

#print axioms d11r4h1At3101To3200.quote
#print axioms d11r4h2At3101To3200.quote
#print axioms d12r4h1At3101To3200.quote
#print axioms d12r4h2At3101To3200.quote

end Koala7000.Anchor25QCert.Upper3101DirectRankFour7045
