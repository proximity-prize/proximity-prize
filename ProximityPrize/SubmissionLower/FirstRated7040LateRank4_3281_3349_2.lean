import ProximityPrize.SubmissionLower.FirstRated7040LateRank4_3281_3349_2CachePart01
import ProximityPrize.SubmissionLower.FirstRated7040LateRank4_3281_3349_2Core
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle001
import ProximityPrize.SubmissionLower.FirstRated7040W11RegularCacheBundle001
import ProximityPrize.SubmissionLower.FirstRated7040W11RegularCacheBundle002

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.LateRank4_3281_3349_2

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨390, 122, 63, 4500000, 1570⟩
  | 1 => ⟨255, 80, 36, 3200000, 2335⟩
  | 2 => ⟨239, 75, 34, 3200000, 2335⟩
  | _ => ⟨390, 122, 63, 4500000, 1570⟩
private def bonds : List AQInterval := [⟨0, 368, 10, 1438428, 1596591, 4873949795, 1479087665, 0⟩, ⟨1, 235, 6, 1596592, 2462155, 33169756851, 32592711396, 0⟩, ⟨2, 191, 2, 2462156, 6084920, 268799626620, 268618046760, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_63, tailRank_122_63)
  | 1 => (Koala7000.Anchor25QCert.W11Regular7040.baseRank_80_36, Koala7000.Anchor25QCert.W11Regular7040.tailRank_80_36)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_122_63, tailRank_122_63)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_122_63.symm
  | 1, _ => Koala7000.Anchor25QCert.W11Regular7040.rank_eq_80_36.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1268520, 284820219, 100502868, 75867316459)
  | 1 => (359640, 52811580, 18566304, 9204077820)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1268520, 284820219, 100502868, 75867316459)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_390_122_63.symm
  | 1, _ => Koala7000.Anchor25QCert.W11Regular7040.groupStats_255_80_36.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_118_61, tailRank_118_61)
  | 1 => (Koala7000.Anchor25QCert.W11Regular7040.baseRank_76_34, Koala7000.Anchor25QCert.W11Regular7040.tailRank_76_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (baseRank_118_61, tailRank_118_61)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => rank_eq_118_61.symm
  | 1, _ => Koala7000.Anchor25QCert.W11Regular7040.rank_eq_76_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1155600, 251996700, 88558410, 65220158700)
  | 1 => (311535, 43733795, 15271165, 7291566975)
  | 2 => (255420, 33503800, 11700656, 5220188380)
  | _ => (1155600, 251996700, 88558410, 65220158700)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_379_118_61.symm
  | 1, _ => Koala7000.Anchor25QCert.W11Regular7040.groupStats_244_76_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_228_71_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 3281 3349 6084920 (390, 132, 64, 4500000) 11 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 4 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p11


end Koala7000.Anchor25QCert.LateRank4_3281_3349_2
